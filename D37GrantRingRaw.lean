module
public import D37GrantBookRaw

/-! A comparison at every lift of one short residue proves a whole
arc of the reduced cycle. Endpoints are checked by exact iteration. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain.Books
set_option maxHeartbeats 8400000
set_option maxRecDepth 14000

inductive Run (B : Bank) : Nat → Nat → Nat → Prop where
  | step {x s y : Nat} (sheets : Sheet B x s 0 81) (start : x < 6561)
      (stop : Stack.advance s x % 6561 = y) : Run B x s y
  | join {x s y t z : Nat} (first : Run B x s y) (last : Run B y t z) :
      Run B x (s+t) z

theorem turn : Stack.advance 6561 0 % 6561 = 0 := by decide +kernel

#print axioms turn
#print axioms Run.join
end CollatzLocal.Frugal.Gain.Books
end
