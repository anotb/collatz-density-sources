module
public import D37GrantRingRaw
public import D37GrantStack
public import D37GrantSource

/-! Only the lower eight trits are used for indexing the arcs. For
every such arc the invoice is checked on each of its 81 possible lifts. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain.Books
open Batch Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 21000
set_option exponentiation.threshold 600000
variable {B : Bank} {W : ℕ → ℕ} {x y z s t j m : ℕ}

theorem within_at (h : within W j = true) (ht : t < j) :
    size rule (W t) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [within,Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hi | rfl
    · exact ih h.1 hi
    · exact h.2

theorem sizes (h : Receipt B 0 2187 m) (i : ℕ) (hi : i < stride)
    (hu : i%3 ≠ 0) : size rule (grid B i) = true := by
  have hd : i%2187%3 = i%3 := Nat.mod_mod_of_dvd _ (by decide)
  unfold stride at hi
  exact within_at (t:=i/2187) (W:=B (i%2187)) (h.1 (i%2187) (Nat.zero_le _) (Nat.mod_lt i (by decide))
    (by rwa [hd])) (by omega)

theorem total_sum (B : Bank) (n : ℕ) :
    total B 0 n = ∑ i ∈ range n, money B i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, zero_add, ih, sum_range_succ]

theorem under (B : Bank) (i n : ℕ) (hi : i < 2187) :
    (∑ k ∈ range n, credit (grid B) (i+2187*k)) =
      if i%3 = 0 then 0 else chips (B i) n := by
  induction n with
  | zero => simp [chips]
  | succ n ih =>
    rw [sum_range_succ,ih,credit,grid,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _
      (by decide),show (i+2187*n)%3 = i%3 by omega,Nat.mod_eq_of_lt hi,
      Nat.div_eq_of_lt hi,zero_add,chips]
    by_cases hu : i%3=0 <;> simp [hu]

theorem amount (B : Bank) : cash (grid B) 0 stride = total B 0 2187 := by
  rw [cash_sum,show stride = 2187 * 81 by decide,← split_sum _ (by decide : 0<2187) 81,
    total_sum]
  exact sum_congr rfl fun i hi => under B i 81 (mem_range.mp hi)

theorem adv (s x : ℕ) : Stack.advance s x = (jump stride)^[s] x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => rw [Stack.advance,ih,Function.iterate_succ_apply]

theorem adv_bound (s : ℕ) (hx : x < 3*stride) :
    (jump stride)^[s] x < 3*stride := by
  induction s generalizing x with
  | zero => exact hx
  | succ s ih =>
    rw [Function.iterate_succ_apply]
    exact ih (Nat.mod_lt _ (by decide))

theorem adv_mod (s : ℕ) {a b : ℕ} (h : a%6561=b%6561) :
    (jump stride)^[s] a % 6561 = (jump stride)^[s] b % 6561 := by
  induction s generalizing a b with
  | zero => exact h
  | succ s ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    apply ih
    unfold jump
    rw [Nat.mod_mod_of_dvd _ (by decide : 6561 ∣ 3*stride),
      Nat.mod_mod_of_dvd _ (by decide : 6561 ∣ 3*stride),Nat.add_mod,Nat.add_mod (4*b),
      Nat.mul_mod,Nat.mul_mod 4 b,h]

theorem runs (p : Pages rule stride (grid B)) (h : Run B x s y) (hz : z < 3*stride)
    (h₀ : z%6561 = x) :
    Section rule stride (grid B) z s ∧ (jump stride)^[s] z % 6561 = y := by
  induction h generalizing z with
  | @step x s y q hx hy =>
    constructor
    · unfold stride at hz
      have hw := q (z/6561) (Nat.zero_le _) (by omega)
      rw [← h₀, Nat.mod_add_div] at hw
      exact Stack.paid p hw
    rw [adv] at hy
    exact (adv_mod s (h₀.trans (Nat.mod_eq_of_lt hx).symm)).trans hy
  | @join x s y t a _ _ l r =>
    obtain ⟨hl,ha⟩ := l hz h₀
    obtain ⟨hr,hb⟩ := r (adv_bound s hz) ha
    refine ⟨hl.append rfl hr,?_⟩
    rwa [Nat.add_comm s,Function.iterate_add_apply]

theorem cycles (p : Pages rule stride (grid B)) (h : Run B 0 6561 0)
    (n : ℕ) : Section rule stride (grid B) 0 (n*6561) ∧
    (jump stride)^[n*6561] 0 % 6561 = 0 := by
  induction n with
  | zero => exact ⟨fun i hi => False.elim (by omega), rfl⟩
  | succ n ih =>
    obtain ⟨hr,hy⟩ := runs p h (adv_bound _ (by decide : 0<3*stride)) ih.2
    rw [Nat.succ_mul]
    refine ⟨ih.1.append rfl hr,?_⟩
    rwa [Nat.add_comm,Function.iterate_add_apply]

theorem ledger (h : Receipt B 0 2187 3152037862702040) (u : Run B 0 6561 0) :
    Ledger (grid B) := by
  refine ⟨sizes h,?_,?_⟩
  · rw [amount,h.2]
    decide +kernel
  · exact (cycles (pages (sizes h)) u 81).1

#print axioms sizes
#print axioms amount
#print axioms runs
#print axioms ledger
end CollatzLocal.Frugal.Gain.Books
end
