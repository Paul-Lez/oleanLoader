# CLAUDE.md

## Project

Pure Lean 4 validator and deserializer for `.olean` binary files. Pinned to `leanprover/lean4:v4.28.0`.

The `lean4/` directory is a read-only reference clone of the Lean 4 source. **Do not write code there.**

## Status

All validation layers are complete and passing on all 2129 stdlib `.olean` files:

- **Layer 0** (`Header.lean`): 88-byte header parsing
- **Layer 1** (`Structural.lean`): single forward-pass, builds `OffsetMap`
- **Layer 2** (`TypeAware.lean` + `Constants.lean`): recursive type-aware validation

`Reconstruct.lean` is also complete. It reconstructs live `Name`, `Level`, `Expr`, `ConstantInfo`, and `Import` objects from validated binary data. `--reconstruct` passes on all 2129 stdlib files including `Init.Prelude` (2165 constants, 0 imports).

## Module layout

| Module | Purpose |
|--------|---------|
| `Util.lean` | Shared `readU64Raw` (LE UInt64 read) and `toHex` (hex formatting). Lowest-level, no local dependencies. |
| `Error.lean` | `OleanError` inductive with all error variants. Imports `Util`. |
| `Reader.lean` | `ReaderState` + `Reader` monad, low-level byte reading. |
| `Header.lean` | Layer 0: 88-byte header parse. |
| `Object.lean` | Object header parsing, tag constants, `ObjectInfo`. |
| `Structural.lean` | Layer 1: forward-pass scan, builds `OffsetMap`. |
| `TypeAware.lean` | Layer 2: recursive type-aware validators (`validateName`, `validateLevel`, `validateExpr`, …). |
| `Constants.lean` | Layer 2 continued: `validateConstantInfo`, `validateModuleData`. |
| `Reconstruct.lean` | Reconstruction of live Lean objects from validated binary data. |

## Key design decisions

- **Monad:** validation uses `ExceptT OleanError (StateM ReaderState)`; reconstruction uses `ExceptT String (StateM State)`.
- **Bool/enum unboxing:** `Bool`, `BinderInfo`, `DefinitionSafety`, `QuotKind` are compiled as `UInt8` scalars in the object's scalar area, not pointer fields. Read them with `readScalarBool`/`readScalarUInt8` at `objOffset + 8 + 8*numPtrs + byteIndex`.
- **`Expr.Data` packing:** Every `Expr` constructor stores a packed `UInt64` (`Data`) at scalar bytes 0–7. This field holds hash, flags (`hasFVar`, `hasExprMVar`, `hasLevelMVar`, `hasLevelParam`), `approxDepth`, and `looseBVarRange`. Fields like `BinderInfo` (for `lam`/`forallE`) and `nonDep` (for `letE`) follow at scalar byte **8**. Never read them at byte 0.
- **`Name.anonymous` and `Level.zero`:** Both are represented as `lean_box(0)` (a scalar, not a heap object) in `.olean` files. Both the validator and reconstructor explicitly accept this. Any other scalar value is an error.
- **Structure inheritance:** `AxiomVal extends ConstantVal` stores `toConstantVal` as a pointer to a separate heap object (field 0), not inline.
- **`Reader.run`:** renamed to `run'` to avoid self-reference; uses `ExceptT.run r |>.run state`.
- **Empty `HashMap`:** use `{}` not `Std.HashMap.empty` in v4.28.0.
- **Hex formatting:** use `toHex : Nat → String` from `Util.lean` (wraps `Nat.toDigits 16`). `s!"..."` interpolation does not support format specifiers in Lean 4.

## Error variants

Key `OleanError` variants (see `Error.lean`):
- `rcError (offset rc : Nat)` — object RC ≠ 0; use for compaction check failures
- `sizeError (offset expected actual : Nat)` — wrong byte count (not for RC checks)
- `typeError (offset : Nat) (path : List String) (expected actual : String)` — currently always emits `offset=0`; threading real offsets is a known deferred improvement

## Next steps

1. Thread `offset` through `validateName`, `validateLevel`, `validateExpr` so `typeError` reports real file offsets instead of 0. The three functions already thread `baseAddr`; adding `offset` follows the same pattern.
2. Wire up `Environment.replay` for kernel-level verification of untrusted constants.
