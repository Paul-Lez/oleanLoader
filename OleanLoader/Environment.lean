import Std
import Lean
import OleanLoader.Error
import OleanLoader.Header
import OleanLoader.Structural
import OleanLoader.ShapeCheck
import OleanLoader.Constants
import OleanLoader.Reconstruct

/-!
Cross-module reconstructed environment. Accumulates constants and module metadata
from multiple `.olean` files into a single queryable structure, mirroring the
`constants` / `const2ModIdx` / `moduleNames` fields of Lean's native `Environment`.
-/

namespace OleanLoader

open Lean

/-- Index identifying a module within a `ReconEnvironment`. -/
abbrev ModuleIdx := Nat

/-- Result of reconstructing a single module's `.olean` file. -/
structure ModuleResult where
  modName    : Name
  imports    : Array Import
  constants  : Std.HashMap Name ConstantInfo
  constOrder : Array Name

/-- A reconstructed environment built from multiple `.olean` files.
    Mirrors the key fields of Lean's `Environment`:
    - `constants`:    all constants across all loaded modules
    - `const2ModIdx`: maps each constant name to its defining module index
    - `moduleNames`:  ordered list of loaded module names
    - `moduleData`:   per-module reconstruction results -/
structure ReconEnvironment where
  constants    : Std.HashMap Name ConstantInfo := {}
  const2ModIdx : Std.HashMap Name ModuleIdx := {}
  moduleNames  : Array Name := #[]
  moduleData   : Array ModuleResult := #[]

namespace ReconEnvironment

/-- The empty environment with no modules loaded. -/
def empty : ReconEnvironment := {}

/-- Number of loaded modules. -/
def numModules (env : ReconEnvironment) : Nat := env.moduleNames.size

/-- Total number of constants across all modules. -/
def numConstants (env : ReconEnvironment) : Nat := env.constants.size

/-- Look up a constant by name. -/
def findConstant? (env : ReconEnvironment) (name : Name) : Option ConstantInfo :=
  env.constants[name]?

/-- Look up which module defines a constant. -/
def getModuleIdxFor? (env : ReconEnvironment) (name : Name) : Option ModuleIdx :=
  env.const2ModIdx[name]?

/-- Get the module name for a `ModuleIdx`. -/
def getModuleName? (env : ReconEnvironment) (idx : ModuleIdx) : Option Name :=
  env.moduleNames[idx]?

/-- Get the module name that defines a given constant. -/
def getModuleFor? (env : ReconEnvironment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name
  env.getModuleName? idx

/-- Validate and reconstruct a single `.olean` file from raw bytes.
    Returns a `ModuleResult` or an error string. -/
def reconstructFromBytes (data : ByteArray) (modName : Name := .anonymous) :
    Except String ModuleResult := do
  let header ← match parseHeader data with
    | .ok h => .ok h
    | .error e => .error s!"header: {e}"
  let map ← match validateStructural data header with
    | .ok m => .ok m
    | .error e => .error s!"structural: {e}"
  let baseAddr := header.baseAddr.toNat
  let tcState : ShapeCheckState := { map }
  match (ShapeChecker.validateModuleData data map.rootOffset baseAddr).run tcState with
  | (.error e, _) => .error s!"shape-check: {e}"
  | (.ok (), _) =>
    match Reconstruct.reconstructModule data map baseAddr with
    | .ok (imports, constMap, constOrder) =>
      .ok { modName, imports, constants := constMap, constOrder }
    | .error e => .error s!"reconstruct: {e}"

/-- Validate and reconstruct a single `.olean` file from disk.
    Returns a `ModuleResult` or an error string. -/
def reconstructFromFile (path : System.FilePath) (modName : Name := .anonymous) :
    IO (Except String ModuleResult) := do
  let data ← IO.FS.readBinFile path
  return reconstructFromBytes data modName

/-- Add a reconstructed module to the environment.
    Constants from the new module are inserted into the global map,
    and each is tagged with the new module's index. -/
def addModule (env : ReconEnvironment) (result : ModuleResult) : ReconEnvironment := Id.run do
  let modIdx := env.moduleNames.size
  let mut constants := env.constants
  let mut const2ModIdx := env.const2ModIdx
  for (name, ci) in result.constants do
    constants := constants.insert name ci
    const2ModIdx := const2ModIdx.insert name modIdx
  return { env with
    constants
    const2ModIdx
    moduleNames  := env.moduleNames.push result.modName
    moduleData   := env.moduleData.push result }

/-- Reconstruct a single `.olean` file and add it to the environment. -/
def loadModule (env : ReconEnvironment) (path : System.FilePath)
    (modName : Name := .anonymous) : IO (Except String ReconEnvironment) := do
  match ← reconstructFromFile path modName with
  | .ok result => return .ok (env.addModule result)
  | .error e => return .error e

/-- Result of loading multiple modules: the environment plus any per-module errors. -/
structure LoadResult where
  env     : ReconEnvironment
  errors  : Array (Name × String) := #[]

/-- Load multiple modules from `(Name, FilePath)` pairs.
    Continues past failures, collecting errors. -/
def loadModules (env : ReconEnvironment)
    (modules : Array (Name × System.FilePath)) : IO LoadResult := do
  let mut current := env
  let mut errors : Array (Name × String) := #[]
  for (modName, path) in modules do
    match ← reconstructFromFile path modName with
    | .ok result => current := current.addModule result
    | .error e => errors := errors.push (modName, e)
  return { env := current, errors }

/-- Load all modules that a Lean `Environment` knows about, using `findOLean`
    to locate each `.olean` file on the search path.
    This is useful for building a `ReconEnvironment` that mirrors an existing
    native environment (e.g., after `Lean.importModules`).

    Requires `Lean.initSearchPath` to have been called. -/
def loadFromNativeEnv (nativeEnv : Lean.Environment) : IO LoadResult := do
  let moduleNames := nativeEnv.header.moduleNames
  let mut modules : Array (Name × System.FilePath) := #[]
  for modName in moduleNames do
    let path ← Lean.findOLean modName
    modules := modules.push (modName, path)
  loadModules empty modules

/-- Convert to a kernel-checked Lean `Environment` by replaying all reconstructed
    constants through the Lean kernel type checker.

    This is the final step of the trusted pipeline:
    1. Validate binary structure (layers 0-2)
    2. Reconstruct live objects (`ReconEnvironment`)
    3. **Replay through kernel** (`toEnvironment`)

    The base environment `baseEnv` should contain all trusted imports that the
    reconstructed constants depend on. For example, if reconstructing a single
    untrusted module that imports Mathlib, `baseEnv` should be the result of
    `Lean.importModules` for Mathlib.

    Unsafe and partial constants are skipped (matching `Lean.Environment.replay`
    behavior). Constructors and recursors are not sent to the kernel directly;
    instead they are verified to match what the kernel generates from the
    corresponding inductive declarations.

    Throws `IO.userError` if the kernel rejects any constant. -/
def toEnvironment (reconEnv : ReconEnvironment) (baseEnv : Lean.Environment) :
    IO Lean.Environment :=
  baseEnv.replay reconEnv.constants

end ReconEnvironment

end OleanLoader
