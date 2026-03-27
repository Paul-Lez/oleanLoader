import Std
import Lean
import OleanLoader.Environment

/-!
`untrusted_import` command: validates and kernel-checks a `.olean` file
before adding its constants to the current environment.

Unlike `import`, this command runs *after* all trusted `import` declarations
and does not load transitive dependencies — the current environment must
already contain everything the untrusted module depends on.

Pipeline:
  1. Resolve the module name to a `.olean` path via `Lean.findOLean`.
  2. Read the file and run the full OleanLoader validation pipeline
     (Layer 0: header, Layer 1: structural, Layer 2: shape-check, reconstruct).
  3. Replay the reconstructed constants through `Lean.Environment.replay`
     (kernel type checking) before adding them to the environment.
  4. Throw an elaboration error if any step fails.
-/

namespace OleanLoader

open Lean Elab Command

/-- `untrusted_import Foo.Bar` — validate and kernel-check `Foo.Bar.olean` before
    adding its constants to the current environment. Errors on any validation or
    kernel-check failure. -/
syntax (name := untrustedImport) "untrusted_import " ident : command

@[command_elab untrustedImport]
def elabUntrustedImport : CommandElab := fun stx => do
  let modName := stx[1].getId
  -- Resolve module name to .olean path on the current search path
  let path ← liftIO <| findOLean modName
  -- Read file bytes
  let data ← liftIO <| IO.FS.readBinFile path
  -- Run full OleanLoader validation + reconstruction pipeline
  let result ←
    match ReconEnvironment.reconstructFromBytes data modName with
    | .error e =>
      throwError "untrusted_import: validation failed for '{modName}':\n{e}"
    | .ok r => pure r
  -- Replay reconstructed constants through the Lean kernel type checker,
  -- then install the resulting environment
  let baseEnv ← getEnv
  let newEnv ← liftIO do
    try
      let reconEnv := ReconEnvironment.empty.addModule result
      ReconEnvironment.toEnvironment reconEnv baseEnv
    catch e =>
      throw <| IO.userError
        s!"untrusted_import: kernel check failed for '{modName}':\n{e.toString}"
  setEnv newEnv

end OleanLoader
