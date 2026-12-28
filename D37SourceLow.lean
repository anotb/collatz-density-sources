module
public import D37Source
public import Level.Five.GateBatchFloor32
public import Level.FixedTime.Word
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time bound below the stored parity certificate.
The count, logarithmic estimate, and base case are adapted from
ListCandidate, ListHistory, ListScores, ListTiny, and ListFloor. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source
open CollatzPosDens CollatzPosDens.Level.FixedTime Real Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace LowProof
/-- Odd departures in i shortcut steps, including the initial departure. -/
def J (y i : ℕ) : ℕ := ∑ j ∈ range i, tmap^[j] y % 2

theorem J_succ (y i : ℕ) : J y (i+1) = J y i + tmap^[i] y % 2 :=
  sum_range_succ _ _

theorem J_le (y i : ℕ) : J y i ≤ i := by
  induction i with
  | zero => simp [J]
  | succ i ih => rw [J_succ]; omega

def Reaches (y n : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ n ∧ collatzAccel^[r] (oddPart y) = 1

theorem t_pos {x : ℕ} (hx : 0 < x) : 0 < tmap x := by
  unfold tmap
  split <;> omega

theorem t_iter_pos {x : ℕ} (hx : 0 < x) (i : ℕ) : 0 < tmap^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact t_pos ih

theorem clock {y : ℕ} (hy : 0 < y) (i : ℕ) :
    collatzAccel^[J y i] (oddPart y) = oddPart (tmap^[i] y) := by
  induction i with
  | zero => simp [J]
  | succ i ih =>
    have hp := t_iter_pos hy i
    rw [J_succ, Nat.add_comm (J y i), Function.iterate_add_apply, ih,
      Function.iterate_succ_apply']
    generalize tmap^[i] y = z at hp ⊢
    rcases Nat.mod_two_eq_zero_or_one z with h | h
    · rw [h, Function.iterate_zero_apply, tmap, ite_eq_left h]
      have he : 2 * (z / 2) = z := by omega
      have hh := oddPart_two_mul (n := z / 2) (by omega)
      rwa [he] at hh
    · rw [h, Function.iterate_one, oddPart_of_odd (Nat.odd_iff.mpr h),
        collatzAccel_eq_oddPart, tmap, ite_eq_right (by omega)]
      have hh := oddPart_two_mul (n := (3*z+1) / 2) (by omega)
      rwa [show 2 * ((3*z+1) / 2) = 3*z+1 by omega] at hh

private def arrives : ℕ → ℕ → Bool
  | 0, y => y == 1
  | n+1, y => (y == 1) || arrives n (tmap y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small : ∀ y < 1024, 0 < y → arrives 200 y = true := by
  decide +kernel

private theorem arrives_sound {n y : ℕ} (h : arrives n y = true) :
    ∃ i ≤ n, tmap^[i] y = 1 := by
  induction n generalizing y with
  | zero =>
    simp only [arrives, beq_iff_eq] at h
    exact ⟨0,le_rfl,h⟩
  | succ n ih =>
    simp only [arrives, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with he | he
    · exact ⟨0,Nat.zero_le _,he⟩
    obtain ⟨i,hi,h₁⟩ := ih he
    exact ⟨i+1, by omega, h₁⟩

theorem tiny {y : ℕ} (hy : 0 < y) (hu : y < 2 ^ 10) : Reaches y 200 := by
  obtain ⟨i,hi,h⟩ := arrives_sound (small y hu hy)
  refine ⟨J y i, (J_le y i).trans hi, ?_⟩
  rw [clock hy, h, oddPart_of_odd (by decide)]

private theorem step_log {x F : ℕ} (hF : 0 < F) (hx : F ≤ x) :
    log (tmap x) ≤ log x + (↑(x % 2) : ℝ) * (log 3 + 1 / (3 * F)) - log 2 := by
  have hp : (0 : ℝ) < x := by exact_mod_cast hF.trans_le hx
  have ht : (0 : ℝ) < tmap x := by exact_mod_cast t_pos (hF.trans_le hx)
  have he := log_mul (by norm_num : (2 : ℝ) ≠ 0) ht.ne'
  rcases Nat.mod_two_eq_zero_or_one x with ho | ho
  · have h : 2 * (tmap x : ℝ) = x := by
      exact_mod_cast (show 2 * tmap x = x by unfold tmap; rw [ite_eq_left ho]; omega)
    rw [h] at he
    rw [ho, Nat.cast_zero]
    linarith only [he]
  · have h : 2 * (tmap x : ℝ) = 3*x+1 := by
      exact_mod_cast (show 2 * tmap x = 3*x+1 by unfold tmap; rw [ite_eq_right (by omega)]; omega)
    rw [h] at he
    rw [ho, Nat.cast_one]
    have hu := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 3 * F)
      (show 3 * (F : ℝ) ≤ 3 * x by exact_mod_cast Nat.mul_le_mul_left 3 hx)
    have hlog := log_le_sub_one_of_pos (by positivity : 0 < (3*(x : ℝ)+1) / (3*x))
    rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hp.ne',
      add_div, div_self (by positivity)] at hlog
    linarith only [he, hlog, hu]

/-- The same growth inequality is used on the 32-bit list floor and
on the 10-bit floor in the parity certificate. -/
theorem segment_log {y i F : ℕ} (hF : 0 < F) (high : ∀ s < i, F ≤ tmap^[s] y) :
    log (tmap^[i] y) ≤ log y + J y i * (log 3 + 1 / (3 * F)) - i * log 2 := by
  induction i with
  | zero => simp [J]
  | succ i ih =>
    have h := ih (fun s hs => high s (by omega))
    have hh := step_log hF (high i (by omega))
    rw [J_succ, Function.iterate_succ_apply']
    push_cast
    linarith only [h, hh]

theorem count_eq (y i : ℕ) : J y i = CollatzLocal.Rival.oddCount y i := by
  induction i with
  | zero => simp [J, CollatzLocal.Rival.oddCount]
  | succ i ih => rw [J_succ, CollatzLocal.Rival.oddCount, ih]

/-- The only use of the stored 32-bit parity certificate. -/
theorem block32 {y : ℕ} (hy : y < 2 ^ 32) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 480 ∧ 43 * J y i ≤ 27 * i := by
  have he := card_eq_zero.mp CollatzLocal.empty_at_32
  have hs : ¬ CollatzLocal.Batch.Survives 480 y := by
    intro h
    have hm : y ∈ (range (2 ^ 32)).filter (CollatzLocal.Batch.Survives 480) :=
      mem_filter.mpr ⟨mem_range.mpr hy, h⟩
    rw [he] at hm
    exact notMem_empty _ hm
  unfold CollatzLocal.Batch.Survives CollatzLocal.Descent.Above at hs
  push Not at hs
  obtain ⟨i,hi,hu,hj⟩ := hs
  exact ⟨i, hi, hu, by rw [count_eq]; exact hj⟩

theorem saving {y i : ℕ} (hy : 0 < y) (hi : 0 < i) (hj : 43 * J y i ≤ 27 * i)
    (high : ∀ s < i, 2 ^ 10 ≤ tmap^[s] y) :
    tmap^[i] y < y ∧ J y i * log 2 + 152 * log (tmap^[i] y) ≤ 152 * log y := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs := mul_le_mul_of_nonneg_right
    (show 43 * (J y i : ℝ) ≤ 27 * i by exact_mod_cast hj) hl.le
  have hp := mul_pos (show (0 : ℝ) < i by exact_mod_cast hi) hl
  have hg := segment_log (by decide : 0 < 2 ^ 10) high
  have hu : log 3 + 1 / (3 * ((2 ^ 10 : ℕ) : ℝ)) ≤ 793/500 * log 2 := by
    push_cast
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have rate := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (J y i))
  refine ⟨?_, by linarith only [hp, hs, hg, rate]⟩
  by_contra! hgt
  have h := log_le_log (show (0 : ℝ) < y by positivity)
    (show (y : ℝ) ≤ tmap^[i] y by exact_mod_cast hgt)
  linarith only [h, hp, hs, hg, rate]

theorem low_clock (y : ℕ) (hy : 2 ^ 10 ≤ y) (hu : y < 2 ^ 32) :
    ∃ r : ℕ, collatzAccel^[r] (oddPart y) = 1 ∧
      (r : ℝ) * log 2 ≤ 680 * log 2 + 152 * (log y - 10 * log 2) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have hy' : 0 < y := by omega
    obtain ⟨i, hi, hu', hj⟩ := block32 hu
    by_cases hlow : ∃ s ≤ i, tmap^[s] y < 2 ^ 10
    · obtain ⟨s, hs, hsmall⟩ := hlow
      obtain ⟨r, hr, he⟩ := tiny (t_iter_pos hy' s) hsmall
      refine ⟨r + J y s, ?_, ?_⟩
      · rw [Function.iterate_add_apply, clock hy', he]
      · have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 10)
          (show (2 : ℝ) ^ 10 ≤ y by exact_mod_cast hy)
        rw [log_pow] at h
        norm_num at h
        have hl : r + J y s ≤ 680 := by have := J_le y s; omega
        have hm := mul_le_mul_of_nonneg_right
          (show ((r + J y s : ℕ) : ℝ) ≤ 680 by exact_mod_cast hl)
          (log_pos (by norm_num : (1 : ℝ) < 2)).le
        linarith only [h, hm]
    push Not at hlow
    obtain ⟨hlt, hsave⟩ := saving hy' hi hj (fun s hs => hlow s hs.le)
    obtain ⟨r, he, hr⟩ := ih _ hlt (hlow i le_rfl) (hlt.trans hu)
    refine ⟨r + J y i, ?_, ?_⟩
    · rw [Function.iterate_add_apply, clock hy', he]
    · rw [Nat.cast_add]
      linarith only [hsave, hr]


theorem below {y : ℕ} (hy : 0 < y) (hu : y < 2^32) : Reaches y 4024 := by
  by_cases h : y < 2 ^ 10
  · obtain ⟨r,hr,he⟩ := tiny hy h
    exact ⟨r, by omega, he⟩
  obtain ⟨r,he,hr⟩ := low_clock y (le_of_not_gt h) hu
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb := log_le_log (show (0 : ℝ) < y by positivity)
    (show (y : ℝ) ≤ 2 ^ 32 by exact_mod_cast hu.le)
  rw [log_pow] at hb
  norm_num at hb
  have hmax : (r : ℝ) ≤ 4024 := by
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hr,hb]
  exact ⟨r, by exact_mod_cast hmax, he⟩

end LowProof

theorem low32 (z : ℕ) (ho : Odd z) (hz : z < 2^32) :
    ∃ i ≤ 4024, collatzAccel^[i] z = 1 := by
  obtain ⟨i,hi,he⟩ := LowProof.below (show 0 < z by have := Nat.odd_iff.mp ho; omega) hz
  rw [oddPart_of_odd ho] at he
  exact ⟨i,hi,he⟩

theorem low20 (z : ℕ) (ho : Odd z) (hz : z < 3^20) :
    ∃ i ≤ 4024, collatzAccel^[i] z = 1 :=
  low32 z ho (hz.trans (by decide))

#print axioms LowProof.block32
#print axioms low32
#print axioms low20
end CollatzLocal.Narrow.DensityRoute.Port.Source
end
