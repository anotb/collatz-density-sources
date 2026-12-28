module
public import D37OriginReset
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

namespace Kernel

/-- A moving cap. Index zero is an untruncated terminal, so horizon h uses
index h+1 to include both endpoints. Each child inherits the stopped budget. -/
def flex (q : Kernel) (w : ℕ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,_,x,b,z => q.value x b*z
  | n+1,m,x,b,z => q.act x b (fun y l =>
      q.flex w n (m+1) y l (q.carry x b * min z (w m)))/e q.κ

namespace Rule
variable {k : Kernel} (p : Rule k) {b : ℕ}

theorem weighted_moment (n : ℕ) (hb : b ≤ 11) :
    avg (p.stride n) (fun x => k.value x b*p.moment n x b) ≤ p.μ b := by
  induction n with
  | zero => simp only [moment,mul_one,stride,pow_zero,μ,le_refl]
  | succ n ih =>
    rw [p.stride_succ]
    refine le_trans (avg_of_three (g:=fun x => k.value x b*p.moment n x b) ?_) ih
    intro x
    simp only [p.period_value n x b _ hb,← mul_sum]
    rw [mul_left_comm 3]
    exact mul_le_mul_of_nonneg_left (p.one_moment n x hb) (k.value_nonneg x hb)

theorem spill {z w : ℝ} (hz : 0 ≤ z) (hw : 0 < w) :
    z - min z w ≤ z^17/(44*w^16) := by
  rcases le_total z w with h|h
  · rw [min_eq_left h,sub_self]
    positivity
  have hp := hw.trans_le h
  rw [min_eq_right h,le_div_iff₀ (by positivity)]
  have hc := Clipped.hinge (w/z) (by positivity)
  field_simp at hc
  linarith only [hc]

include p in
theorem flex_one (w : ℕ → ℝ) (m x : ℕ) (hb : b ≤ 11) (z : ℝ) :
    k.flex w 1 m x b z = k.value x b * min z (w m) := by
  rw [flex]
  simp only [flex,k.act_const]
  by_cases hx : x%3=0
  · simp [Z,k.no_move hx,value,hx]
  have hh := e_pos k.κ
  have hd := p.paid x b hx hb
  unfold carry
  field_simp

include p in
theorem flex_flat (w : ℕ → ℝ) (n m x : ℕ) (hb : b ≤ 11)
    (h : ∀ j, m ≤ j → j ≤ m+n → w j = 1) (z : ℝ) :
    k.flex w (n+1) m x b z = k.val n x b z := by
  induction n generalizing m x b z with
  | zero => rw [p.flex_one w m x hb,h _ le_rfl (by omega),val]
  | succ n ih =>
    rw [flex,val,h _ le_rfl (by omega)]
    congr 1
    apply sum_congr rfl
    intro i _
    exact congrArg (_ * ·) (ih _ _ (k.next_le b i)
      (fun j hj hj' => h j (by omega) (by omega)) _)

include p in
theorem flex_cap (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (n m x : ℕ)
    (hb : b ≤ 11) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ k.flex w n m x b z ∧ k.flex w n m x b z ≤ k.value x b * z := by
  induction n generalizing m x b z with
  | zero => exact ⟨mul_nonneg (k.value_nonneg x hb) hz,le_rfl⟩
  | succ n ih =>
    have h₀ := mul_nonneg (k.carry_nonneg x hb) (le_min hz (hw m).le)
    constructor
    · rw [flex]
      exact div_nonneg (k.act_nonneg x b fun y _ hl => (ih _ y hl h₀).1) (e_pos _).le
    · refine le_trans (b:=k.flex w 1 m x b z) ?_ ?_
      · rw [flex,flex]
        exact div_le_div_of_nonneg_right (k.act_mono fun y _ hl => (ih _ y hl h₀).2)
          (e_pos _).le
      · rw [p.flex_one w m x hb]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (k.value_nonneg x hb)

private theorem transfer {U d R A V Y t z : ℝ} (hd : 0 < d) (hU : 0 < U)
    (hr : R = d*V/U) (hV : 0 ≤ V) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (ht : 0 ≤ t) (hz : t ≤ z) :
    A*(R*t)^17*Y/d ≤ V*(R^16/U * A)*z^17*Y := by
  have hv : 0 ≤ V*(R^16/U * A) := mul_nonneg hV (mul_nonneg
    (div_nonneg (Even.pow_nonneg (by decide : Even 16) _) hU.le) hA)
  calc
    _ = V*(R^16/U * A)*t^17*Y := by rw [hr];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hz _) hv) hY

/-- Incremental loss for a single new trit, under absolutely any positive
schedule. The past contributes only through the upper bound on z. -/
theorem flex_loss (w : ℕ → ℝ) (hw : ∀ j, 0 < w j) (n m x : ℕ) (hb : b ≤ 11)
    {z : ℝ} (hz : 0 ≤ z) :
    k.flex w n m x b z - k.flex w (n+1) m x b z ≤
      k.value x b * (p.moment n x b / p.growth^n) * z^17 /
        (44*(w (m+n))^16) := by
  induction n generalizing m x b z with
  | zero =>
    rw [p.flex_one w m x hb,flex,moment,pow_zero,div_one,mul_one,Nat.add_zero,
      ← mul_sub,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (spill hz (hw _)) (k.value_nonneg x hb)
  | succ n ih =>
    rw [flex,flex,← sub_div,show m+(n+1)=m+1+n by omega]
    by_cases hx : x%3=0
    · simp [k.no_move hx,value,hx]
    let u := k.carry x b * min z (w m)
    have hu : 0 ≤ u := mul_nonneg (k.carry_nonneg x hb) (le_min hz (hw m).le)
    let A := k.act x b (fun y l => k.value y l * p.moment n y l) / p.growth^n
    let Y := (44*(w (m+1+n))^16)⁻¹
    have hh := e_pos k.κ
    calc
      _ ≤ A*u^17*Y/e k.κ := by
        apply div_le_div_of_nonneg_right _ hh.le
        unfold A Y
        rw [act,act,act,← sum_sub_distrib,sum_div,sum_mul,sum_mul]
        apply sum_le_sum
        intro i _
        rw [← mul_sub]
        refine (mul_le_mul_of_nonneg_left (ih (m+1) (target x i) (k.next_le b i) hu)
          (k.weight_pos i).le).trans_eq ?_
        ring
      _ ≤ _ := by
        rw [p.charge_one,div_eq_mul_inv _ (44*_)]
        exact transfer hh (p.paid x b hx hb) rfl (k.value_nonneg x hb)
          (div_nonneg (k.act_nonneg _ _ (fun y _ hl =>
            mul_nonneg (k.value_nonneg _ hl) (p.moment_nn _ y hl)))
            (pow_nonneg p.growth_pos.le _))
          (inv_nonneg.mpr (mul_nonneg (by norm_num) (Even.pow_nonneg (by decide : Even 16) _)))
          (le_min hz (hw m).le) (min_le_left _ _)

#print axioms flex_loss
#print axioms weighted_moment
end Rule
end Kernel

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
