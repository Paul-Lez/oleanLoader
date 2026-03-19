/-!
Shared low-level utilities used across all validation layers:
little-endian UInt64 reading and hexadecimal formatting.
This module has no local dependencies and sits at the bottom of the import graph.
-/

namespace OleanLoader

/-- Format a Nat as a hexadecimal string with "0x" prefix. -/
def toHex (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- Read a little-endian UInt64 from a ByteArray at the given offset.
    Shared across all validation layers to avoid duplication. -/
def readU64Raw (data : ByteArray) (offset : Nat) : UInt64 :=
  let b0 := (data.get! offset).toUInt64
  let b1 := (data.get! (offset + 1)).toUInt64
  let b2 := (data.get! (offset + 2)).toUInt64
  let b3 := (data.get! (offset + 3)).toUInt64
  let b4 := (data.get! (offset + 4)).toUInt64
  let b5 := (data.get! (offset + 5)).toUInt64
  let b6 := (data.get! (offset + 6)).toUInt64
  let b7 := (data.get! (offset + 7)).toUInt64
  b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
  (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56)

end OleanLoader
