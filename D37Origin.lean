module
public import D37SourceBuild
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

/-- The low cutoff uses the same coordinates as Ray.signedAt. -/
def lowMark (θ : ℝ) := (Ray.D 21 0:ℝ)*θ*3
def top : ℕ := 2^14233
def roof : ℕ := 2^14274

theorem top_roof : top ≤ roof :=
  Nat.pow_le_pow_right (by decide) (by decide : 14233 ≤ 14274)

theorem low_top : 3^23 < top := by unfold top;decide +kernel

theorem lowMark_bounds {θ : ℝ} (h : 1 ≤ θ ∧ θ ≤ 3) :
    (3:ℝ)^22 ≤ lowMark θ ∧ lowMark θ ≤ 3^23 := by
  unfold lowMark Ray.D
  push_cast
  constructor <;> linarith only [h.1,h.2]

/-- The predecessor label is recovered from the forward orbit back
to the last switch. It does not depend on an inverse trajectory choice. -/
def label : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,y => Profile.Credit.label (label k (collatzAccel y)) (Ray.valuation y)

theorem label_le (j x : ℕ) : label j x ≤ 11 := by
  cases j with
  | zero => simp [label]
  | succ j => exact min_le_left _ _

def saved (n y : ℕ) : Prop :=
  (n=44346 → 2^942 ≤ y) ∧ (n=74727 → 2^2209 ≤ y) ∧ (n=99308 → 2^3871 ≤ y)

def inside (θ : ℝ) (y : ℕ) : Prop := lowMark θ ≤ y ∧ y < top

def Edge (n y : ℕ) : Prop :=
  Odd y ∧ y%3 ≠ 0 ∧ Ray.valuation y ≤ 42 ∧
  (99308 ≤ n → Ray.valuation y ≤ 30 ∧
    2 ≤ label (n-99308) (collatzAccel y)+Ray.valuation y)

/-- Exactly the vertices from which the inverse construction can make
another paid move. Both height tests precede the three root tests. -/
inductive Live (θ : ℝ) : ℕ → ℕ → Prop where
  | seed {y} (state : inside θ y) (odd : Odd y) (unit : y%3 ≠ 0)
      (exit : (collatzAccel y:ℝ) < lowMark θ) : Live θ 1 y
  | child {n y} (parent : Live θ n (collatzAccel y)) (edge : Edge n y)
      (state : inside θ y) (keep : saved (n+1) y) : Live θ (n+1) y

variable {θ : ℝ} {n m x y : ℕ}

theorem Live.spec (h : Live θ n y) :
    0 < n ∧ inside θ y ∧ Odd y ∧ y%3 ≠ 0 ∧ saved n y := by
  cases h with
  | seed hs ho hu _ => exact ⟨by decide,hs,ho,hu,by simp [saved]⟩
  | child _ he hs hk => exact ⟨Nat.zero_lt_succ _,hs,he.1,he.2.1,hk⟩

theorem Live.ends (h : Live θ n y) : (collatzAccel^[n] y:ℝ) < lowMark θ := by
  induction h with
  | seed _ _ _ hx => exact hx
  | child _ _ _ _ ih => exact ih

theorem Live.earlier (h : Live θ n y) (j : ℕ) (hj : j < n) :
    Live θ (n-j) (collatzAccel^[j] y) := by
  induction h generalizing j with
  | seed hs ho hu hx =>
    have : j=0 := by omega
    subst j
    exact .seed hs ho hu hx
  | @child k y hp he hs hk ih =>
    cases j with
    | zero => exact .child hp he hs hk
    | succ j =>
      rw [Nat.succ_sub_succ_eq_sub,Function.iterate_succ_apply]
      exact ih j (by omega)

theorem Live.unique (h : Live θ n y) (k : Live θ m y) : n=m := by
  rcases lt_trichotomy n m with a|a|a
  · exact ((not_lt_of_ge (k.earlier n a).spec.2.1.1) h.ends).elim
  · exact a
  · exact ((not_lt_of_ge (h.earlier m a).spec.2.1.1) k.ends).elim

def date (θ : ℝ) (x : ℕ) : ℕ :=
  if h : ∃ n, Live θ n x then Classical.choose h else 0

theorem Live.date_eq (h : Live θ n y) : date θ y = n := by
  rw [date,dite_eq_left (show ∃ k, Live θ k y from ⟨n,h⟩)]
  exact h.unique (Classical.choose_spec (show ∃ k, Live θ k y from ⟨n,h⟩)) |>.symm

theorem live_date (h : 0 < date θ y) : Live θ (date θ y) y := by
  unfold date at *
  split at h
  · rename_i he
    rw [dite_eq_left he]
    exact Classical.choose_spec he
  · exact (lt_irrefl _ h).elim

theorem Live.depart (h : Live θ (n+1) y) (hn : 0 < n) :
    Live θ n (collatzAccel y) ∧ Edge n y := by
  cases h with
  | seed => omega
  | child hp he _ _ => exact ⟨hp,he⟩

theorem Live.credit (h : Live θ (99308+n) y) :
    Nonempty (CreditSegment y n) := by
  let z := fun i => collatzAccel^[n-i] y
  let g := fun i => Ray.valuation (z (i+1))
  let count := fun i => ∑ k ∈ range i, g k
  have hz (i : ℕ) (hi : i ≤ n) : Live θ (99308+i) (z i) := by
    have h₁ := h.earlier (n-i) (by omega)
    rw [show 99308+n-(n-i)=99308+i by omega] at h₁
    exact h₁
  have step (i : ℕ) (hi : i < n) : collatzAccel (z (i+1)) = z i := by
    change collatzAccel (collatzAccel^[n-(i+1)] y) = collatzAccel^[n-i] y
    conv_rhs => rw [show n-i=n-(i+1)+1 by omega,Function.iterate_succ_apply']
  have speed (i : ℕ) (hi : i ≤ n) : 2*i + label i (z i) ≤ count i := by
    induction i with
    | zero => simp [count,label]
    | succ i ih =>
      have hh := (hz (i+1) hi).depart (n:=99308+i) (by omega)
      have he := (hh.2.2.2.2 (by omega)).2
      rw [Nat.add_sub_cancel_left,step i hi] at he
      have hc : count (i+1)=count i+Ray.valuation (z (i+1)) :=
        sum_range_succ _ _
      rw [hc,label,step i hi,Profile.Credit.label]
      have h₁ := ih (by omega)
      omega
  refine ⟨⟨z,count,(hz 0 (Nat.zero_le _)).spec.2.2.2.2.2.2 rfl,
    by simp [z],by simp [count],fun i hi => le_trans (Nat.le_add_right _ _) (speed i hi),?_⟩⟩
  intro i hi
  refine ⟨g i,(Ray.isOdd _).mpr (hz (i+1) hi).spec.2.2.1,sum_range_succ _ _,?_⟩
  have he := two_pow_mul_collatzAccel (z (i+1))
  rw [step i hi] at he
  exact he.symm

theorem Live.before_deadline (h : Live θ n x) : n < 99308+24975 := by
  by_contra! hn
  have h₁ := h.earlier (n-(99308+24975)) (by omega)
  rw [show n-(n-(99308+24975))=99308+24975 by omega] at h₁
  obtain ⟨w⟩ := h₁.credit
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁.spec.2.1.2
    (by positivity : (0:ℕ)<3^24975)
  have h₃ : (3:ℕ)^24975 * top ≤ 2^(2*24975)*2^3870 := by
    unfold top
    decide +kernel
  exact (not_le_of_gt h₂) (h₃.trans (credit_growth w))

theorem edge_size (hy : Edge n y) (hx : collatzAccel y < top) : y < roof := by
  have h := two_pow_mul_collatzAccel y
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hy.2.2.1) hx.le
  change 2^(padicValNat 2 (3*y+1))*collatzAccel y ≤ _ at h₁
  rw [h] at h₁
  have h₂ : (2:ℕ)^42*top ≤ 3*roof := by unfold top roof;decide +kernel
  exact (Nat.mul_lt_mul_left (by decide : 0 < 3)).mp (Nat.lt_of_succ_le (h₁.trans h₂))

theorem crossing (hθ : 1 ≤ θ ∧ θ ≤ 3) (h : Live θ n (collatzAccel y))
    (he : Edge n y) (hy : top ≤ y) : Origin y := by
  have hl : collatzAccel^[n+1] y < 3^23 := by
    have h₀ := h.ends.trans_le (lowMark_bounds hθ).2
    exact_mod_cast h₀
  refine ⟨he.1,he.2.1,hy,⟨_,he.2.2.1,(two_pow_mul_collatzAccel _).symm⟩,
    n+1,by omega,hl,?_,?_⟩
  · intro j hj hj'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hj') with h'|h'
    · subst j;exact hl.trans low_top
    · exact (h.earlier j h').spec.2.1.2
  · intro j _ hj
    have h₁ := h.earlier (n-(99308+j)) (by omega)
    rw [show n-(n-(99308+j))=99308+j by omega] at h₁
    rw [show n+1-(99308+j) = n-(99308+j)+1 by omega,Function.iterate_succ_apply]
    exact h₁.credit

/-- One set for every threshold realization. -/
def population := (range roof).filter Origin

theorem mem_population : y ∈ population ↔ Origin y :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.height.2,h⟩⟩

theorem payer_site (hy : y ∈ population) : collatzAccel y ∈ range roof := by
  obtain ⟨n,hp,-,h,-⟩ := (mem_population.mp hy).descent
  exact mem_range.mpr ((h 1 (by decide) hp).trans_le top_roof)

#print axioms Live.unique
#print axioms Live.credit
#print axioms Live.before_deadline
#print axioms crossing
#print axioms mem_population

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
