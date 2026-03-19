import OleanLoader.Error
import OleanLoader.Util
import OleanLoader.Reader

/-!
Layer 0: parsing and validation of the 88-byte `.olean` file header.
Checks magic bytes, version, and 64KB alignment of the base address.
-/

namespace OleanLoader

/-- Parsed representation of the 88-byte `.olean` file header. -/
structure OleanHeader where
  version     : UInt8
  flags       : UInt8
  leanVersion : String
  githash     : String
  baseAddr    : UInt64
  deriving Repr

/-- Total size of the `.olean` header: magic(5) + version(1) + flags(1) + leanVersion(33) + githash(40) + baseAddr(8). -/
def headerSize : Nat := 88

/-- Extract a null-padded ASCII string from a ByteArray -/
private def extractNullPaddedString (data : ByteArray) (offset len : Nat) : String :=
  let bytes := data.extract offset (offset + len)
  -- Find the first null byte or take the whole thing
  let end_ := bytes.data.findIdx? (· == 0) |>.getD len
  let truncated := bytes.extract 0 end_
  -- Try UTF-8 decode; these are ASCII strings so this should always work
  match String.fromUTF8? truncated with
  | some s => s
  | none => "<invalid>"


/-- Parse and validate the 88-byte olean header -/
def parseHeader (data : ByteArray) : Except OleanError OleanHeader := do
  -- Check minimum size
  if data.size < headerSize then
    throw (.boundsError 0 headerSize data.size)
  -- Check magic "olean" at bytes 0-4
  let magic := data.extract 0 5
  if magic != ⟨#[0x6F, 0x6C, 0x65, 0x61, 0x6E]⟩ then  -- "olean"
    let magicStr := (String.fromUTF8? magic).getD
      (magic.data.foldl (fun s b => s ++ s!"\\x{b.toNat}") "")
    throw (.headerError "magic" "olean" magicStr)
  -- Check version at byte 5
  let version := data.get! 5
  if version != 2 then
    throw (.headerError "version" "2" (toString version.toNat))
  -- Flags at byte 6
  let flags := data.get! 6
  -- Lean version string at bytes 7-39 (33 bytes)
  let leanVersion := extractNullPaddedString data 7 33
  -- Git hash at bytes 40-79 (40 bytes)
  let githash := extractNullPaddedString data 40 40
  -- Base address at bytes 80-87 (uint64 LE)
  let baseAddr := readU64Raw data 80
  -- Validate base_addr is 64KB aligned
  if baseAddr.toNat &&& 0xFFFF != 0 then
    throw (.headerError "baseAddr" "64KB aligned" (toHex baseAddr.toNat))
  return { version, flags, leanVersion, githash, baseAddr }

end OleanLoader
