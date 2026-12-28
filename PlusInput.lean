module
public meta import Lean
/-! Read a proposed integer packet at elaboration. The kernel sees only a Nat literal. -/
open Lean Elab Term

namespace CollatzLocal.Narrow.RangePlus

private meta partial def readInteger (b : ByteArray) (start n : Nat) : Nat :=
  if n <= 8 then Id.run do
    let mut v := 0
    for j in [0:n] do
      v := (v <<< 8) + b[start+n-1-j]!.toNat
    return v
  else
    let m := n/2
    readInteger b start m + (readInteger b (start+m) (n-m) <<< (8*m))

public meta initialize binary : IO.Ref (String × ByteArray) ← IO.mkRef ("", ByteArray.empty)

elab "prpacket% " file:str " at " off:num " width " len:num : term => do
  let (name,buf) ← binary.get
  let file := file.getString
  let (i,n) := (off.getNat,len.getNat)
  let b ← if name == file then pure buf else do
    let data ← IO.FS.readBinFile (((System.FilePath.mk (← Lean.getFileName)).parent.getD ".") / ".lake" / "build" / "tables" / file)
    binary.set (file,data)
    pure data
  unless i+n ≤ b.size do throwError "short packet"
  pure (mkNatLit (readInteger b i n))

public def format : Nat := 32
#print axioms format
end CollatzLocal.Narrow.RangePlus
