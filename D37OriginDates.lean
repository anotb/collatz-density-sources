module
public import D37OriginBills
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

/-! Age charges on explicitly defined sets of odd integers. -/

def backLow (θ : ℝ) (n y : ℕ) : Prop :=
  Odd y ∧ y%3≠0 ∧
  (∀ i < n, lowMark θ ≤ (collatzAccel^[i] y:ℝ)) ∧
  (collatzAccel^[n] y:ℝ) < lowMark θ

variable {θ : ℝ} {n y : ℕ}

theorem Live.back (h : Live θ n y) : backLow θ n y :=
  ⟨h.spec.2.2.1,h.spec.2.2.2.1,fun i hi => (h.earlier i hi).spec.2.1.1,h.ends⟩

theorem beyond (ht : 1≤θ ∧ θ≤3) (h : Live θ n (collatzAccel y))
    (he : Edge n y) (hy : top ≤ y) : backLow θ (n+1) y := by
  refine ⟨he.1,he.2.1,?_,h.ends⟩
  intro i hi
  cases i with
  | zero =>
    exact (lowMark_bounds ht).2.trans
      (by exact_mod_cast (low_top.le.trans hy) : (3:ℝ)^23 ≤ y)
  | succ i => exact h.back.2.2.1 i (by omega)

theorem backLow.above (ht : 1≤θ ∧ θ≤3) (h : backLow θ n y) (i : ℕ) (hi : i<n) :
    3^22 ≤ collatzAccel^[i] y := by
  exact_mod_cast (lowMark_bounds ht).1.trans (h.2.2.1 i hi)

theorem backLow.below (ht : 1≤θ ∧ θ≤3) (h : backLow θ n y) :
    (collatzAccel^[n] y:ℝ) ≤ e 48 := by
  have hx := e_nat 48
  norm_num at hx
  exact (h.2.2.2.le.trans (lowMark_bounds ht).2).trans (by norm_num;linarith only [hx])

def earlyDates (u : ℝ) := (range 135920).filter (fun n : ℕ => (n:ℝ) ≤ u)

def earlyAt (θ t u : ℝ) (y : ℕ) : ℝ :=
  ∑ n ∈ earlyDates u, if backLow θ n y ∧ e t ≤ y then (y:ℝ)^(-0.950:ℝ) else 0

def firstEarly (θ : ℝ) (y : ℕ) : ℝ :=
  ∑ j ∈ range 8980, earlyAt θ (1.58496*(21+(j+1:ℕ))) (1.5*(j+1:ℕ)-200) y

def firstFast (θ : ℝ) (y : ℕ) : ℝ :=
  earlyAt θ 14233 (0.9473*14233-200) y

theorem earlyAt_nn (θ t u : ℝ) (y : ℕ) : 0 ≤ earlyAt θ t u y :=
  sum_nonneg fun _ _ => by split <;> positivity

theorem firstEarly_nn (θ : ℝ) (y : ℕ) : 0 ≤ firstEarly θ y :=
  sum_nonneg fun _ _ => earlyAt_nn _ _ _ _

theorem firstFast_nn (θ : ℝ) (y : ℕ) : 0 ≤ firstFast θ y := earlyAt_nn _ _ _ _

theorem earlyAt_ge {t u : ℝ} (h : backLow θ n y) (hn : n<135920)
    (ha : (n:ℝ) ≤ u) (hy : e t ≤ y) : (y:ℝ)^(-0.950:ℝ) ≤ earlyAt θ t u y := by
  have hi : n∈earlyDates u := mem_filter.mpr ⟨mem_range.mpr hn,ha⟩
  refine le_trans ?_ (single_le_sum (f:=fun m => if backLow θ m y ∧ e t ≤ y
    then (y:ℝ)^(-0.950:ℝ) else 0) (fun _ _ => by split <;> positivity) hi)
  rw [ite_eq_left (And.intro h hy)]

theorem earlyAt_bound (w : Duration.Profile) (hθ : 1≤θ ∧ θ≤3) {t : ℝ}
    (ht : 0≤t) (u : ℝ) : (∑ y ∈ range roof, earlyAt θ t u y) ≤
      unpaid (44+(0.53534-0.950)*t+0.437705*u) 135920 := by
  let S := fun n => (range roof).filter (fun y => backLow θ n y ∧ e t ≤ y)
  have H (n : ℕ) : Duration.History t 48 n (S n) := by
    refine ⟨fun y hy => (mem_filter.mp hy).2.1.1,
      fun y hy => (mem_filter.mp hy).2.1.2.1,
      fun y hy => (mem_filter.mp hy).2.2,
      fun y hy => (mem_filter.mp hy).2.1.above hθ,
      fun y hy => (mem_filter.mp hy).2.1.below hθ⟩
  refine Duration.ByAge.done w (t:=t) (cutoff:=u)
    ⟨earlyDates u,S,fun _ hn => mem_range.mp (mem_filter.mp hn).1,
      fun _ hn => (mem_filter.mp hn).2,fun n _ => H n,?_⟩ ht |>.bound
  unfold earlyAt S
  rw [sum_comm]
  simp only [sum_filter]
  exact le_rfl

theorem firstEarly_bound (w : Duration.Profile) (hθ : 1≤θ ∧ θ≤3) :
    ∑ y ∈ range roof, firstEarly θ y ≤ earlyCharge := by
  unfold firstEarly earlyCharge
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  unfold earlyExp
  exact earlyAt_bound w hθ (by positivity) _

theorem firstFast_bound (w : Duration.Profile) (hθ : 1≤θ ∧ θ≤3) :
    ∑ y ∈ range roof, firstFast θ y ≤ unpaid fast₀ 135920 :=
  earlyAt_bound w hθ (by norm_num : (0:ℝ) ≤ 14233) _

theorem trit_height (θ : ℝ) (ht : 1≤θ) (j y : ℕ)
    (h : Ray.Incident (PhysicalProof.depth j) y θ) :
    e (1.58496*(21+(j+1:ℕ))) ≤ y := by
  have h₃ : e 1.58496 ≤ (3:ℝ) := by
    unfold e
    apply power_top 4953 3125 <;> norm_num
  have h₀ := pow_le_pow_left₀ (e_pos _).le h₃ (PhysicalProof.depth j)
  have h₁ : (3:ℝ)^(PhysicalProof.depth j) = (Ray.D (PhysicalProof.depth j) 0:ℝ) := by
    simp only [Ray.D,pow_zero,one_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [e,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),h₁] at h₀
  have h₂ : (21:ℝ)+(j+1:ℕ) = (PhysicalProof.depth j:ℝ) := by
    unfold PhysicalProof.depth;push_cast;rfl
  rw [h₂]
  exact h₀.trans ((le_mul_of_one_le_right (by positivity) ht).trans h.1)

/-- All high short-age tests for one of the three later rows. -/
def shortDates (w : Row) :=
  (range 15000).filter fun j : ℕ => (j:ℝ)<w.q*14233/w.κ

def fastSite (w : Row) (j y : ℕ) : Prop :=
  Odd y ∧ y%3 ≠ 0 ∧ top ≤ y ∧
    (∀ i < j, 3^22 ≤ collatzAccel^[i] y) ∧
    (collatzAccel^[j] y:ℝ) ≤ e ((w.q*14233-w.κ*j)/w.r)

def fastFee (w : Row) (j y : ℕ) :=
  e (-w.B-w.κ*j) * ((y:ℝ)^(-(1-w.c)) * (collatzAccel^[j] y:ℝ)^(-w.r))

def fast (w : Row) (y : ℕ) :=
  ∑ j ∈ shortDates w, if fastSite w j y then fastFee w j y else 0

theorem fastFee_nn (w : Row) (j y : ℕ) : 0 ≤ fastFee w j y :=
  mul_nonneg (e_pos _).le (by positivity)

theorem fast_nn (w : Row) (y : ℕ) : 0 ≤ fast w y := by
  apply sum_nonneg
  intro j _
  split
  · exact fastFee_nn _ _ _
  · exact le_rfl

theorem real_high (hy : top ≤ y) : e 14233 ≤ y := by
  have h : e 14233 = (2:ℝ)^14233 := e_nat 14233
  rw [h]
  exact_mod_cast hy

theorem fast_bound (v : Duration.Profile) {w : Row} (hw : Admissible w) :
    ∑ y ∈ range roof, fast w y ≤ w.fast := by
  let S := fun j => (range roof).filter (fastSite w j)
  have hh (j : ℕ) : Duration.History 14233 ((w.q*14233-w.κ*j)/w.r) j (S j) := by
    exact ⟨fun y hy => (mem_filter.mp hy).2.1,fun y hy => (mem_filter.mp hy).2.2.1,
      fun y hy => real_high (mem_filter.mp hy).2.2.2.1,
      fun y hy => (mem_filter.mp hy).2.2.2.2.1,fun y hy => (mem_filter.mp hy).2.2.2.2.2⟩
  refine (PhysicalProof.EarlyTurn.done v
    ⟨shortDates w,S,fun _ hj => (mem_filter.mp hj).2,fun j _ => hh j,?_⟩ hw).bound hw
  unfold fast
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  unfold S
  rw [sum_filter]
  exact le_rfl

theorem full_eq (h : Live θ n (collatzAccel y)) :
    Tables.full n y = fastFee (phase n) (index n+1) y := by
  have hx := (root_live h).spec.2.2.1.pos
  have hr : (rootAt n (collatzAccel y):ℝ)^(-(phase n).r) =
      e (-(phase n).r * bits (rootAt n (collatzAccel y))) := by
    rw [mul_comm,e,Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    exact congrArg (fun z : ℝ => z^(-(phase n).r)) (e_bits hx).symm
  have he : collatzAccel^[index n+1] y = rootAt n (collatzAccel y) := rfl
  rw [Tables.full,fastFee,he,hr,Nat.cast_add,Nat.cast_one,
    show -(1-(phase n).c) = (phase n).c-1 by ring]
  unfold price
  rw [div_eq_mul_inv,← e_neg,← e_add]
  have h' : -(phase n).B-(phase n).κ*index n-(phase n).r*bits (rootAt n (collatzAccel y))+
      -(phase n).κ = -(phase n).B-(phase n).κ*((index n:ℝ)+1)+
        (-(phase n).r*bits (rootAt n (collatzAccel y))) := by ring
  rw [h',e_add]
  ring

theorem fast_charge (ht : 1 ≤ θ ∧ θ ≤ 3) (h : Live θ n (collatzAccel y))
    (he : Edge n y) (hy : top ≤ y) (hm : ¬mature n (collatzAccel y))
    (hn : 44346 ≤ n) (hw : Admissible (phase n)) :
    Tables.full n y ≤ fast (phase n) y := by
  let w := phase n
  let j := index n+1
  rw [mature,ite_eq_right (not_lt.mpr hn)] at hm
  have hh : w.κ*j+w.r*bits (rootAt n (collatzAccel y)) < w.q*14233 := by
    rw [show (j:ℝ) = (index n:ℝ)+1 by unfold j;push_cast;rfl]
    exact not_le.mp hm
  have hb : 0 ≤ bits (rootAt n (collatzAccel y)) := by
    simpa only [Nat.cast_zero] using
      bits_le (show 2^0≤rootAt n (collatzAccel y) from (root_live h).spec.2.2.1.pos)
  have hr : 0<w.r := hw.rpos
  have hk : 0<w.κ := hw.kpos
  have hj : (j:ℝ)<w.q*14233/w.κ :=
    (lt_div_iff₀ hk).mpr (by linarith only [hh,mul_nonneg hr.le hb])
  have hd : j∈shortDates w := mem_filter.mpr
    ⟨mem_range.mpr (by exact_mod_cast hj.trans_le hw.time),hj⟩
  have hf : fastSite w j y := by
    have h₁ := beyond ht h he hy
    have hp := baseDate_pos n
    refine ⟨he.1,he.2.1,hy,fun i hi => h₁.above ht i (by unfold j index at hi;omega),?_⟩
    have hz : bits (rootAt n (collatzAccel y)) ≤ (w.q*14233-w.κ*j)/w.r :=
      (le_div_iff₀ hr).mpr (by linarith only [hh])
    have h₂ := e_mono hz
    rw [e_bits (root_live h).spec.2.2.1.pos] at h₂
    exact h₂
  refine le_trans ?_ (single_le_sum (f:=fun z =>
    if fastSite w z y then fastFee w z y else 0)
    (fun z _ => by split;exact fastFee_nn _ _ _;exact le_rfl) hd)
  rw [ite_eq_left hf]
  exact (full_eq h).le

#print axioms firstEarly_bound
#print axioms firstFast_bound
#print axioms trit_height
#print axioms fast_bound
#print axioms fast_charge

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
