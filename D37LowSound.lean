module
public import D37LowCore
public import Level.Five.GateBatchLayer

/-! Recovery of the exact remaining population, including unbounded lanes. -/
@[expose] public section
namespace CollatzLocal.LowCheck
open Finset CollatzLocal.Batch CollatzLocal.Rival CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 1300000

theorem trail_iff (x s t : ℕ) :
    trail (tmap^[s] x) s (oddCount x s) t = true ↔
    ∀ i, s < i → i ≤ s+t → 27*i < 43*oddCount x i := by
  induction t generalizing s with
  | zero =>
    simp only [trail,true_iff]; intros; omega
  | succ t ih =>
    have h : step (tmap^[s] x) = tmap^[s+1] x := by
      rw [Function.iterate_succ_apply']
      rfl
    have ho : oddCount x s + tmap^[s] x % 2 = oddCount x (s+1) := rfl
    simp only [trail,Bool.and_eq_true,Nat.blt_eq,h,ho,ih]
    constructor
    · rintro ⟨a,b⟩ i hi hj
      rcases (show i = s + 1 ∨ s + 1 < i by omega) with rfl | lt
      · exact a
      exact b i lt (by omega)
    intro he
    exact ⟨he _ (by omega) (by omega),fun i hi hj => he i (by omega) (by omega)⟩

theorem trail_zero (x t : ℕ) : trail x 0 0 t = true ↔ Survives t x := by
  simpa only [Survives, CollatzLocal.Descent.Above, oddCount, Function.iterate_zero_apply,
    Nat.zero_add] using trail_iff x 0 t

theorem tally_eq (t M x q : ℕ) : tally t M x q = weigh t M q x := by
  unfold weigh
  induction q with
  | zero => simp [tally]
  | succ q ih =>
    rw [tally,ih,sum_range_succ,yes]
    simp only [trail_zero]

variable {x k t M q a c n r : ℕ}

theorem sound (h : Span k t M q a c n r) : Ledger k t M q a c n r := by
  induction h with
  | packet v => exact ledger_of_verified v
  | @one a c x r hl hu hx he =>
    have item : x ∈ keep k a c := mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,hu⟩,(trail_zero _ _).mp hx⟩
    refine ⟨hl.trans hu.le,card_pos.mpr ⟨_,item⟩,?_⟩
    intro hc
    have heq : ({x} : Finset ℕ) = keep k a c :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr item) (by rw [hc,card_singleton])
    rw [← heq,sum_singleton,← tally_eq,he]
  | join _ _ hv hw => exact ledger_merge hv hw

theorem count_step (h : Span k t M q 0 M n r) (hk : k ≤ t)
    (hp : q = 1 ∨ M = 2 ^ k) (hc : remaining M k = n) :
    remaining (M*q) t = r := by
  rw [sum_stage hk hp]
  exact (sound h).exact_count (by rw [all_keep]; exact hc)

theorem first_step (h : Span k t (2^k) q 0 (2^k) n r) (hk : k ≤ t)
    (hs : 2^k < base-1) (hn : firstCount k = n) :
    remaining (2^k*q) t = r :=
  count_step h hk (.inr rfl) ((population hs).symm.trans hn)

theorem next_step (h : Span k t M 1 0 M n r) (hk : k ≤ t)
    (hc : remaining M k = n) : remaining M t = r := by
  simpa only [mul_one] using count_step h hk (.inl rfl) hc

#print axioms trail_zero
#print axioms tally_eq
#print axioms sound
#print axioms first_step
#print axioms next_step

end CollatzLocal.LowCheck
end
