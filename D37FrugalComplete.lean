module
public import D37FrugalWalk
public import D37OriginOrbit

/-! From contiguous sweeps to the full trit grid. Short or exact rows
can be inserted at any position. The proof uses no distribution claim. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4500000

variable {c : Config} {W : ℕ → ℕ} {s x w t k : ℕ}

def Section (c : Config) (s : ℕ) (W : ℕ → ℕ) (x t : ℕ) : Prop :=
  ∀ i<t, ∀ j<K, let z := (jump s)^[i] x
    z%3 ≠ 0 → row c (expand s W) (Pages.line s z j) = true

theorem Section.append {y : ℕ}
    (h : Section c s W x k) (hn : (jump s)^[k] x = y)
    (h' : Section c s W y t) : Section c s W x (k+t) := by
  intro i hi j hj
  rcases lt_or_ge i k with hk|hk
  · exact h _ hk _ hj
  have e : (jump s)^[i] x = (jump s)^[i-k] y := by
    rw [← hn,← Function.iterate_add_apply,Nat.sub_add_cancel hk]
  dsimp only
  rw [e]
  exact h' _ (by omega) _ hj

theorem Section.priced (p : Pages c s W) (h : (sweep c s W t x).2 = true) :
    Section c s W x t := p.covers t x h

theorem jump_mod (s x : ℕ) : jump s (x%(3*s)) = (4*x+1)%(3*s) := by
  unfold jump
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod]

theorem orbit (s t : ℕ) : (jump s)^[t] 0 = Sibling.core t % (3*s) := by
  induction t with
  | zero => rw [Function.iterate_zero_apply,Sibling.core,Nat.zero_mod]
  | succ t ih => rw [Function.iterate_succ_apply',ih,jump_mod,Sibling.step]

theorem reached (hs : 3*s = 3^w) (hx : x<3*s) :
    ∃ i<3*s, (jump s)^[i] 0 = x := by
  obtain ⟨i,hi,he⟩ := Sibling.covers (w:=w) (x:=x) (hx.trans_eq hs)
  exact ⟨i,hi.trans_eq hs.symm,by rw [orbit,hs,he]⟩

theorem Pages.checked (p : Pages c s W) (hs : 3*s = 3^w) (h : Section c s W 0 (3*s)) :
    Checked c (expand s W) := by
  have hq := p.suit
  refine ⟨hq.pos,hq.ternary,hq.lower,hq.larger,(block_iff ..).mpr ?_⟩
  intro z _ hz
  rw [zero_add] at hz
  by_cases hu : z%3=0
  · simp [atRow,hu]
  have hp : 0 < 3*s := Nat.mul_pos (by decide) p.pos
  have hm : c.n = K*(3*s) := by rw [p.stride];unfold N K;ring
  have hj : z/(3*s) < K := (Nat.div_lt_iff_lt_mul hp).mpr (hz.trans_eq hm)
  obtain ⟨i,hi,he⟩ := reached hs (Nat.mod_lt z hp)
  have ha := h i hi (z/(3*s)) hj
  have hb : z%(3*s)%3 ≠ 0 := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 s)];exact hu
  dsimp only at ha
  rw [he,Pages.line,Nat.mod_add_div] at ha
  have hr := p.all _ hz hu
  simp only [atRow,beq_iff_eq,hu,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    false_or]
  exact ⟨hr,ha hb⟩

#print axioms Section.append
#print axioms Section.priced
#print axioms Pages.checked
end CollatzLocal.Frugal
end
