import OleanLoader.Util

/-!
Error types for `.olean` validation. Defines `OleanError`, a single inductive covering
all failure modes across layers 0–2 (header, structural, and type-aware validation).
-/

namespace OleanLoader

inductive OleanError where
  | headerError   (field : String) (expected actual : String)
  | boundsError   (offset : Nat) (needed available : Nat)
  | alignError    (offset : Nat)
  | tagError      (offset : Nat) (tag : UInt8) (context : String)
  | arityError    (offset : Nat) (typeName : String) (expected actual : Nat)
  | pointerError  (offset : Nat) (fieldIdx : Nat) (target : Nat) (msg : String)
  | typeError     (offset : Nat) (path : List String) (expected actual : String)
  | utf8Error     (offset : Nat)
  | sizeError     (offset : Nat) (expected actual : Nat)
  | rcError       (offset : Nat) (rc : Nat)
  deriving Repr, BEq

instance : ToString OleanError where
  toString
    | .headerError field expected actual =>
      s!"header error: {field}: expected {expected}, got {actual}"
    | .boundsError offset needed available =>
      s!"bounds error at offset {offset}: need {needed} bytes, only {available} available"
    | .alignError offset =>
      s!"alignment error at offset {offset}: not 8-byte aligned"
    | .tagError offset tag context =>
      s!"tag error at offset {offset}: unexpected tag {tag} in {context}"
    | .arityError offset typeName expected actual =>
      s!"arity error at offset {offset}: {typeName} expects {expected} fields, got {actual}"
    | .pointerError offset fieldIdx target msg =>
      s!"pointer error at offset {offset}, field {fieldIdx}, target {target}: {msg}"
    | .typeError offset path expected actual =>
      s!"type error at offset {offset} (path: {path}): expected {expected}, got {actual}"
    | .utf8Error offset =>
      s!"UTF-8 error at offset {offset}: invalid UTF-8 encoding"
    | .sizeError offset expected actual =>
      s!"size error at offset {offset}: expected size {expected}, got {actual}"
    | .rcError offset rc =>
      s!"object RC error at offset {offset}: expected RC=0, got {toHex rc} (object not properly compacted)"

end OleanLoader
