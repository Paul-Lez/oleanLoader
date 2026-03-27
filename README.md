# oleanLoader

A pure Lean 4 validator and deserializer for `.olean` binary files.

Lean 4's standard `.olean` loader (`compact.cpp` + `module.cpp`) memory-maps a compacted
region and performs pointer relocation with no bounds checking, tag validation, or structural
verification. A corrupted or malicious `.olean` can cause undefined behavior.
**oleanLoader** validates every byte before use and can reconstruct live `ConstantInfo` objects
from the binary data, suitable for trusted proof checking of untrusted modules.

Tested against all 2129 `.olean` files in the Lean 4 v4.28.0 standard library with zero failures.

## Building

Requires [elan](https://github.com/leanprover/elan) with Lean 4 v4.28.0.

```bash
lake build
```

## Usage

```bash
# Validate an .olean file (structural + shape checking)
oleanloader file.olean

# Structural validation only (skip shape checking)
oleanloader file.olean --no-shape-check

# Reconstruct constants from binary data
oleanloader file.olean --reconstruct

# Show object statistics
oleanloader file.olean --stats

# Validate multiple files
oleanloader *.olean
```

**Exit codes:** 0 = all files valid, 1 = at least one invalid, 2 = usage error.

### Example output

```
Init/Prelude.olean: OK (reconstructed 2165 constants, 0 imports)
  First constants: [Monad.rec, UInt8.recOn, Lean.SourceInfo.rec, ...]
```

With `--stats`:
```
Init/Prelude.olean: OK (81702 objects)
  Objects: 81702
  Total pointer fields: 210457
  Total scalar bytes (ctors): 694400
  Objects by tag:
    Ctor(0): 12977
    Ctor(5): 26306
    Array: 156
    String: 3822
    ...
```

## Architecture

The validation pipeline has three layers, plus optional reconstruction and kernel replay:

```
  .olean bytes
       |
       v
  +---------+
  | Header   |  Parse & validate 88-byte olean header
  | (Layer 0)|  magic, version, base_addr alignment
  +----+-----+
       | OleanHeader
       v
  +----------+
  |Structural|  Single forward pass over compacted region
  |(Layer 1) |  Build OffsetMap, validate DAG invariant
  +----+-----+
       | OffsetMap (HashMap Nat ObjectInfo)
       v
  +----------+
  |  Shape   |  Recursive descent from root
  |(Layer 2) |  Validate shapes: Name, Level, Expr, ConstantInfo
  +----+-----+
       | validated
       v
  +-----------+
  |Reconstruct|  Build live Lean objects from binary data
  |(Optional) |  -> Array Import x HashMap Name ConstantInfo
  +-----+-----+
        | ConstantInfo map
        v
  +-----------+
  |  Kernel   |  Replay constants through Lean kernel
  |(Optional) |  via Environment.replay
  +-----------+
```

### Module overview

| Module | Purpose |
|--------|---------|
| `OleanLoader.Error` | `OleanError` inductive with 9 variants and human-readable `ToString` |
| `OleanLoader.Reader` | Bounds-checked `Reader` monad (`ExceptT OleanError (StateM ReaderState)`) with byte-reading primitives |
| `OleanLoader.Header` | Parses the 88-byte `.olean` header: magic, version, flags, lean version, git hash, base address |
| `OleanLoader.Object` | Object header parsing, tag constants, size computation for all object types (constructors, arrays, strings, MPZ, thunks, etc.) |
| `OleanLoader.Structural` | Single forward-pass structural validation; builds `OffsetMap` from byte offsets to `ObjectInfo`; enforces the children-before-parents DAG invariant |
| `OleanLoader.ShapeCheck` | Recursive descent shape validators for `Name`, `Level`, `Expr`, `List`, `Array`, `Option`, `Prod`; uses `visited` set to handle DAG sharing |
| `OleanLoader.Constants` | Shape validators for `ConstantInfo` (8 variants), all `*Val` structures, `ReducibilityHints`, `RecursorRule`, `Import`, and `ModuleData` |
| `OleanLoader.Reconstruct` | Reconstructs live Lean objects (`Name`, `Level`, `Expr`, `ConstantInfo`, `Import`) from validated binary data using memoized offset-keyed `HashMap`s |
| `OleanLoader.ForwardReconstruct` | Alternative bottom-up (linear scan) reconstruction; builds untyped `ReconValue` tree then extracts typed objects |
| `OleanLoader.Environment` | Cross-module `ReconEnvironment` and `toEnvironment` (kernel replay via `Lean.Environment.replay`) |
| `Main` | CLI entry point with `--stats`, `--no-shape-check`, `--reconstruct`, `--forward-reconstruct`, and `--list-constants` flags |

## Binary format details

### Olean header (88 bytes)

| Offset | Size | Field |
|--------|------|-------|
| 0 | 5 | Magic: `"olean"` |
| 5 | 1 | Version (must be 2) |
| 6 | 1 | Flags (bit 0 = GMP) |
| 7 | 33 | Lean version string (null-padded) |
| 40 | 40 | Git hash (null-padded hex) |
| 80 | 8 | Base address (`uint64`, little-endian) |

### Compacted region

After the header, 8 bytes store the root object pointer, followed by a sequence of Lean runtime
objects laid out children-before-parents. Each object has an 8-byte header:

| Offset | Size | Field |
|--------|------|-------|
| 0 | 4 | RC (must be 0 in compacted regions) |
| 4 | 2 | `cs_sz` (compact size, constructors only) |
| 6 | 1 | `m_other` (num pointer fields for ctors, elem size for scalar arrays) |
| 7 | 1 | Tag (0-243 = constructor, 246 = array, 249 = string, 250 = MPZ, ...) |

Pointer fields are stored as absolute addresses (`base_addr + offset`). Scalars use
tagged encoding: `lean_box(n) = (n << 1) | 1`.

### Key layout discoveries (v4.28.0)

These details were reverse-engineered during development and differ from what naive
source-level analysis might suggest:

- **Bool/enum unboxing:** `Bool`, `BinderInfo`, `DefinitionSafety`, and `QuotKind` fields
  in structures are compiled as `UInt8` scalars in the object's scalar area, not as pointer fields.
  This reduces `m_other` counts compared to naive field counting.

- **Structure inheritance (`extends`) is nested:** `AxiomVal extends ConstantVal` stores
  `toConstantVal` as a separate heap object pointed to by field 0, not flattened inline.

- **ConstantInfo is a real wrapper:** Each `ConstantInfo` variant (tag 0-7) is a constructor
  with `m_other=1`, pointing to the `*Val` object. Constructor argument unboxing does NOT
  apply here.

- **GMP MPZ layout:** On distributed toolchains, `Nat` values exceeding `lean_box` range use
  GMP's `mpz_struct`: `_mp_alloc(4) + _mp_size(4) + _mp_d(8) + limbs(8 each)`. The sign
  is encoded in `_mp_size` (negative = negative number).

- **Expr.proj stores `idx` as a pointer field:** `Expr.proj` has 3 pointer fields
  (typeName, idx, struct), not 2+scalar as one might assume from the kernel C++ header.

- **ModuleData has 5 pointer fields:** `isModule : Bool` is unboxed to the scalar area,
  leaving `imports`, `constNames`, `constants`, `extraConstNames`, `entries` as the 5 pointer fields.

## Intended use case: verifying untrusted oleans

The primary motivation is a safe pipeline for verifying untrusted `.olean` files:

1. **Load trusted imports normally** using `Lean.importModules`
2. **Validate and reconstruct** the untrusted `.olean` with oleanLoader
3. **Replay constants** through the Lean kernel using `Environment.replay`

This gives kernel-level verification of untrusted modules without exposing the runtime to
potentially malformed binary data. The trusted imports provide the necessary base environment,
while only the untrusted module goes through the safe reconstruction path.

## Limitations

- Pinned to Lean 4 v4.28.0. Object layouts (especially scalar unboxing patterns) may
  change between Lean versions.
- `EnvExtensionEntry` data in `ModuleData.entries` is opaque and not reconstructed.
- `MData` (metadata annotations on expressions) is reconstructed as empty (`{}`).
- No multi-part file support (`.olean.server`, `.olean.private`) yet.
- `Environment.replay` integration is available via `ReconEnvironment.toEnvironment` but not
  yet exposed as a CLI flag -- the caller must invoke it programmatically.

## License

See [LICENSE](LICENSE) for details.
