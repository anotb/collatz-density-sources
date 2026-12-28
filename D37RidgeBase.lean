module
public import PlusSeal
public import PlusCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Every open band starting at cutoff four contains a point reaching
one within two odd departures. The growth estimate covers the cutoffs
from 2^18 onward without rounding the count down. -/
@[expose] public section
namespace CollatzLocal.Narrow.Renew
open Five Finset CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace RidgeBase

private def Good (x : ℕ) : Prop :=
  3 ≤ x ∧ Odd x ∧ collatzAccel (collatzAccel x) = 1 ∧
    ∃ k : ℕ, collatz^[k] (collatz x) = 1 ∧ (k:ℝ) + 1 ≤ 10.42818 * Real.log x

private theorem three : Good 3 := by
  refine ⟨by decide,⟨1,rfl⟩,by decide +kernel,6,by decide +kernel,?_⟩
  norm_num
  linarith only [Real.log_three_gt_d9]

private theorem five : Good 5 := by
  refine ⟨by decide,⟨2,rfl⟩,by decide +kernel,4,by decide +kernel,?_⟩
  norm_num
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 5)
  linarith only [Real.log_three_gt_d9,h]

private theorem rise {x : ℕ} (h : Good x) : Good (4*x+1) := by
  obtain ⟨hx,ho,he,k,hk,ht⟩ := h
  have hodd := Nat.odd_iff.mp ho
  have next : collatzAccel (4*x+1) = collatzAccel x := by
    rw [collatzAccel_eq_oddPart,collatzAccel_eq_oddPart,
      show 3*(4*x+1)+1 = 2*(2*(3*x+1)) by omega,
      oddPart_two_mul (by positivity),oddPart_two_mul (by positivity)]
  have extra : collatz^[2] (collatz (4*x+1)) = collatz x := by
    change collatz (collatz (collatz (4*x+1))) = collatz x
    simp only [collatz]
    split_ifs <;> omega
  refine ⟨by omega,Nat.odd_iff.mpr (by omega),by rw [next,he],k+2,?_,?_⟩
  · rw [Function.iterate_add_apply,extra,hk]
  have hp : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 2*x)
    (show 2*(x:ℝ) ≤ ↑(4*x+1:ℕ) by exact_mod_cast (by omega : 2*x ≤ 4*x+1))
  rw [Real.log_mul (by norm_num) hp.ne'] at hh
  rw [Nat.cast_add,Nat.cast_ofNat]
  linarith only [hh,ht,Real.log_two_gt_d9]

private theorem band (N : ℕ) (h : 4 ≤ N) :
    ∃ x, x < N ∧ N < 3*x ∧ Good x := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hlo : N < 14
    · by_cases h₃ : N < 9
      · exact ⟨3,by omega,by omega,three⟩
      exact ⟨5,by omega,by omega,five⟩
    obtain ⟨x,hx,hy,hg⟩ := ih ((N+2)/4) (by omega) (by omega)
    exact ⟨4*x+1,by omega,by omega,rise hg⟩

theorem nonempty {N : ℕ} (h : 4 ≤ N) : 1 ≤ (clockBand N).card := by
  obtain ⟨x,hx,hy,hl,ho,he,k,hk,ht⟩ := band N h
  refine card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr hx,hy,ho,?_,?_⟩⟩
  · exact ⟨k+1,Nat.le_floor (by push_cast; exact ht),hk⟩
  refine ⟨2,Nat.le_floor ?_,he⟩
  have hc := Real.log_le_log (by norm_num : (0:ℝ) < 3)
    (show (3:ℝ) ≤ x by exact_mod_cast hl)
  rw [Nat.cast_ofNat]
  linarith only [hc,Real.log_three_gt_d9]

end RidgeBase

theorem ridge_finite {N : ℕ} (h : 4 ≤ N) (hi : N ≤ 2^300000) :
    N ≤ 2^30022 * (clockBand N).card := by
  rcases lt_or_ge N (2^18) with hn | hn
  · refine hn.le.trans ?_
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by decide : 18 ≤ 30022)).trans
      (Nat.le_mul_of_pos_right _ (RidgeBase.nonempty h))
  exact interpolate (k:=1) (by decide) (_root_.CollatzLocal.Narrow.RangePlus.verified.power N hn) hi (by decide)

#print axioms RidgeBase.nonempty
#print axioms ridge_finite
end CollatzLocal.Narrow.Renew
end
