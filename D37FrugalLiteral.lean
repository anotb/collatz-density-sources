module
public meta import Lean.Elab.Term
public meta import Lean.Elab.BuiltinTerm

/-! Decode nine hexadecimal digits per proposed entry, in low-to-high
order. The generated expression is a single natural constant. Only the
candidate data passes through this parser. -/
public meta section
open Lean Elab Term
namespace CollatzLocal.Frugal.Input

private def fields (v : ByteArray) (a n : Nat) : Nat → Nat
  | 0 => Id.run do
    let mut x := 0
    for j in [0:n] do
      let mut word := 0
      for k in [0:9] do
        let c := v[9*(a+j)+k]!.toNat
        word := 16*word + if c < 65 then c - 48 else c - 87
      x := x + (word <<< (64*j))
    return x
  | h+1 =>
    let l := n/2
    fields v a l h + (fields v (a+l) (n-l) h <<< (64*l))

elab "digits64% " s:str : term => do
  let v := s.getString.toUTF8
  unless v.size % 9 == 0 do throwError "incomplete word"
  return mkRawNatLit (fields v 0 (v.size/9) (Nat.log2 (v.size/9) - 5))

end CollatzLocal.Frugal.Input
end

@[expose] public section
theorem CollatzLocal.Frugal.Input.packedDecimal : (8273:Nat) + ((7:Nat) <<< 64) = 129127208515966869585 := by decide +kernel
#print axioms CollatzLocal.Frugal.Input.packedDecimal
end
