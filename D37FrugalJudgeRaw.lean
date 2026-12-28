module
public import D37ProfileData
public import D37FrugalRaw
/-! A sufficient exact simultaneous test for the three denominators. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Batch PredictJet

def judge (n bound x d e f : Nat) : Bool :=
  leAll n x (2^29*d) && leAll n x (2^29*e) && leAll n x (2^29*f) &&
    leAll n (upper n x d + upper n x e + upper n x f + 135*repeatOnes n) (bound*repeatOnes n)

def fee : Nat → Nat
  | 0 => 0
  | i+1 => 1 + (69 * fee i + 63)/64

theorem fee16 : fee 16 = 45 := by decide +kernel

theorem trial : judge 4 749566597 (2^28 * repeatOnes 4) (2*repeatOnes 4)
    (repeatOnes 4) (repeatOnes 4) = true := by decide +kernel
#print axioms trial
#print axioms fee16
end CollatzLocal.Frugal
end
