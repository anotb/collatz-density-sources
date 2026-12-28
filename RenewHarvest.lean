module

public import RenewAntichain
public import RenewEstimate

/-!
# Quantitative antichains

The stopping predicate Q can prescribe a landing in the clock band,
a time budget, or a property of the receivers themselves. The same
algebra handles every such cut.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Finset

def Harvest (m n X C : ℕ) (Q : ℕ → Prop) (y w : ℕ) : Prop :=
  ∃ A : Finset ℕ, Cut Q y A ∧ Estimate m n X C (3*y+1) w A.card

namespace Harvest

variable {m n X C y z w u v D a b p q : ℕ} {Q : ℕ → Prop}

theorem stop {B L t : ℕ} (hy : Reaches y) (hq : Q y)
    (hs : X ≤ 2^B*(3*y+1)) (hw : w ≤ 2^L*t) :
    Harvest m n X (2^(B*m+L*n) * t^n) Q y w := by
  refine ⟨{y},Cut.singleton hy hq,?_⟩
  rw [card_singleton]
  exact Estimate.stop hs hw

theorem rise (h : Harvest m n X C Q (4*y+1) u) (hD : 0 < D)
    (hp : p^n * 4^m ≤ D^n) (hw : D*w ≤ p*u) :
    Harvest m n X C Q y w := by
  obtain ⟨A,ha,hg⟩ := h
  have h₁ := hg.reprice (x:=3*y+1) (a:=4) (b:=1) (p:=p) (D:=D)
    (by decide) (by omega) (by rw [one_pow,mul_one]; exact hp)
  exact ⟨A,ha.rise,h₁.collect hD hw⟩

theorem split (h : Harvest m n X C Q (4*y+1) u) (k : Harvest m n X C Q z v)
    (hy : 1 < y) (hz : collatzAccel z = y) (hs : b*(3*z+1) ≤ a*(3*y+1))
    (hD : 0 < D) (hb : 0 < b) (hp : p^n * 4^m ≤ D^n)
    (hq : q^n * a^m ≤ D^n * b^m) (hw : D*w ≤ p*u + q*v) :
    Harvest m n X C Q y w := by
  obtain ⟨A,ha,hg⟩ := h
  obtain ⟨B,hb',hh⟩ := k
  obtain ⟨hc,he⟩ := Cut.combine hy hz ha hb'
  have h₁ := hg.reprice (x:=3*y+1) (a:=4) (b:=1) (p:=p) (D:=D)
    (by decide) (by omega) (by rw [one_pow,mul_one]; exact hp)
  refine ⟨_,hc,?_⟩
  rw [he]
  exact (h₁.join (hh.reprice hb hs hq)).collect hD hw

theorem root {N B L t : ℕ} (h : Harvest m n (3*N) (2^B * t^n) Q y t)
    (ht : 0 < t) (hc : 2^B * (3*y+1)^m ≤ 2^L * 3^m) :
    ∃ A : Finset ℕ, Cut Q y A ∧ N^m ≤ 2^L * A.card^n := by
  obtain ⟨A,ha,hg⟩ := h
  exact ⟨A,ha,hg.root ht hc⟩

end Harvest

#print axioms Harvest.stop
#print axioms Harvest.rise
#print axioms Harvest.split
#print axioms Harvest.root
end CollatzLocal.Narrow.Renew
end
