module
public import D37LowSound
public import D37SourceLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convert four checked partitions into the small-start bound for the K4 argument. -/
@[expose] public section
namespace CollatzLocal.LowCheck
open Batch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem empty_of_layers
    (a : Span 32 84 4294967296 22 0 4294967296 42597303 59456176)
    (b : Span 84 154 94489280512 1 0 94489280512 59456176 2663281)
    (c : Span 154 284 94489280512 1 0 94489280512 2663281 15920)
    (d : Span 284 600 94489280512 1 0 94489280512 15920 0) :
    remaining 94489280512 600 = 0 := by
  have h : remaining 94489280512 84 = 59456176 :=
    first_step (k := 32) (t := 84) (q := 22) (n := 42597303) (r := 59456176)
      a (by decide) (by decide +kernel) (by decide +kernel)
  exact next_step d (by decide) (next_step c (by decide) (next_step b (by decide) h))

#print axioms empty_of_layers
end CollatzLocal.LowCheck

namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Small
open CollatzPosDens CollatzPosDens.Level.FixedTime Real Finset LowProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable (hz : CollatzLocal.Batch.remaining 94489280512 600 = 0)
include hz

theorem block {y : ℕ} (hy : y < 94489280512) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 600 ∧ 43 * J y i ≤ 27 * i := by
  have he := card_eq_zero.mp hz
  have hs : ¬ CollatzLocal.Batch.Survives 600 y := by
    intro h
    have hm : y ∈ (range (94489280512)).filter (CollatzLocal.Batch.Survives 600) :=
      mem_filter.mpr ⟨mem_range.mpr hy, h⟩
    rw [he] at hm
    exact notMem_empty _ hm
  unfold CollatzLocal.Batch.Survives CollatzLocal.Descent.Above at hs
  push Not at hs
  obtain ⟨i,hi,hu,hj⟩ := hs
  exact ⟨i, hi, hu, by rw [count_eq]; exact hj⟩

theorem clock37 (y : ℕ) (hy : 2 ^ 10 ≤ y) (hu : y < 94489280512) :
    ∃ r : ℕ, collatzAccel^[r] (oddPart y) = 1 ∧
      (r : ℝ) * log 2 ≤ 800 * log 2 + 152 * (log y - 10 * log 2) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have hy' : 0 < y := by omega
    obtain ⟨i, hi, hu', hj⟩ := block hz hu
    by_cases hlow : ∃ s ≤ i, tmap^[s] y < 2 ^ 10
    · obtain ⟨s, hs, hsmall⟩ := hlow
      obtain ⟨r, hr, he⟩ := tiny (t_iter_pos hy' s) hsmall
      refine ⟨r + J y s, ?_, ?_⟩
      · rw [Function.iterate_add_apply, LowProof.clock hy', he]
      · have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 10)
          (show (2 : ℝ) ^ 10 ≤ y by exact_mod_cast hy)
        rw [log_pow] at h
        norm_num at h
        have hl : r + J y s ≤ 800 := by have := J_le y s; omega
        have hm := mul_le_mul_of_nonneg_right
          (show ((r + J y s : ℕ) : ℝ) ≤ 800 by exact_mod_cast hl)
          (log_pos (by norm_num : (1 : ℝ) < 2)).le
        linarith only [h, hm]
    push Not at hlow
    obtain ⟨hlt, hsave⟩ := saving hy' hi hj (fun s hs => hlow s hs.le)
    obtain ⟨r, he, hr⟩ := ih _ hlt (hlow i le_rfl) (hlt.trans hu)
    refine ⟨r + J y i, ?_, ?_⟩
    · rw [Function.iterate_add_apply, LowProof.clock hy', he]
    · rw [Nat.cast_add]
      linarith only [hsave, hr]


theorem below37 {y : ℕ} (hy : 0 < y) (hu : y < 94489280512) : Reaches y 4904 := by
  by_cases h : y < 2 ^ 10
  · obtain ⟨r,hr,he⟩ := tiny hy h
    exact ⟨r, by omega, he⟩
  obtain ⟨r,he,hr⟩ := clock37 hz y (le_of_not_gt h) hu
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb := log_le_log (show (0 : ℝ) < y by exact_mod_cast hy)
    (show (y : ℝ) ≤ 2 ^ 37 by exact_mod_cast (show y ≤ 2^37 by omega))
  rw [log_pow] at hb
  norm_num at hb
  have hmax : (r : ℝ) ≤ 4904 := by
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hr,hb]
  exact ⟨r, by exact_mod_cast hmax, he⟩

theorem odd_start (z : ℕ) (ho : Odd z) (hu : z < 94489280512) :
    ∃ i ≤ 4904, collatzAccel^[i] z = 1 := by
  obtain ⟨i,hi,he⟩ := below37 hz (show 0 < z by have := Nat.odd_iff.mp ho; omega) hu
  rw [oddPart_of_odd ho] at he
  exact ⟨i,hi,he⟩

theorem low_of_empty : Low := by
  intro z ho hu
  obtain ⟨i,hi,he⟩ := odd_start hz z ho (hu.trans (by decide))
  exact ⟨i, hi.trans (by decide), he⟩

#print axioms block
#print axioms odd_start
#print axioms low_of_empty
end CollatzLocal.Narrow.DensityRoute.Port.Source.Small
end
