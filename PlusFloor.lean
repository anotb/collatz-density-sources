module

public import PlusRows

/-! A uniform lower bound on every zero-credit entrance. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Pack CollatzLocal.Batch

def aboveFloor (n L : Nat) (p : Nat → Nat) (h : Nat) : Bool :=
  compareAll n (L * repeatOnes n) (clean n (p h))

def Support {m e : Nat} (p : Prices m e) (f L U : Nat) : Prop :=
  ∃ w, Table p w f ∧ (∀ z, L ≤ w 0 z) ∧ (∀ d z, d ≤ 13 → w d z ≤ U)

theorem Support.cert {m e f L U : Nat} {p : Prices m e} (h : Support p f L U) :
    Certificate p f := by
  obtain ⟨w,t,_⟩ := h
  exact ⟨w,t⟩

#print axioms aboveFloor
#print axioms Support.cert
end CollatzLocal.Narrow.RangePlus
end
