module

public import PlusGrowth
public import PlusFloor

/-!
# Clocks and finite cutoffs implied by the new prices

The count uses the original odd band and both original deadlines. A later
estimate may take over at any endpoint covered by the transfer.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Five

set_option exponentiation.threshold 1000

variable {N B P h k : ℕ}

theorem cost : 8192^9 * 206^10 * 16^9 ≤ 2^216 * (3:ℕ)^9 := by decide +kernel

theorem Certificate.power (t : Certificate nine 206) (N : ℕ) (h : 2^18 ≤ N) :
    N^9 ≤ 2^216 * (clockBand N).card^10 :=
  power_of_certificate t cost N h

theorem Certificate.count (t : Certificate nine 206) (hl : 18 ≤ h) (hk : 216 + 10*k ≤ 9*h) :
    2^k ≤ (clockBand (2^h)).card := by
  apply (Nat.pow_le_pow_iff_left (by decide : (10:ℕ) ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos 216)
  refine le_trans ?_ (t.power (2^h) (Nat.pow_le_pow_right (by decide) hl))
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem floor_of_count (hp : 18 ≤ P)
    (hc : 2^18 ≤ N → N ≤ 2^P * (clockBand N).card) :
    ⌊(1 / 2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  apply clock_floor_of_large
  intro hN
  have hN' : 2^P ≤ N := by exact_mod_cast hN
  have hg := hc ((Nat.pow_le_pow_right (by decide) hp).trans hN')
  apply Nat.floor_le_of_le
  rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℚ) < 2^P)]
  exact_mod_cast hg

theorem Certificate.finite_bound (t : Certificate nine 206) (hn : N ≤ 2^B)
    (hb : B+216 ≤ 10*P) : ⌊(1 / 2^P : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  floor_of_count (by omega) fun h =>
    Renew.interpolate (k:=1) (by decide) (t.power N h) hn (by omega)

theorem Certificate.merge (t : Certificate nine 206) (hb : B+216 ≤ 10*P)
    (late : 2^B ≤ N → N ≤ 2^P * (clockBand N).card) :
    ⌊(1 / 2^P : ℚ) * N⌋₊ ≤ (clockBand N).card := by
  rcases le_total N (2^B) with h | h
  · exact t.finite_bound h hb
  exact floor_of_count (by omega) fun _ => late h

theorem Certificate.finite_k4 (t : Certificate nine 206) (N : ℕ) (h : N ≤ 2^655144) :
    ⌊(1 / 2^(65536 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  t.finite_bound h (by decide)

theorem Certificate.finite_k3 (t : Certificate nine 206) (N : ℕ) (h : N ≤ 2^2344) :
    ⌊(1 / 2^(256 : ℕ) : ℚ) * N⌋₊ ≤ (clockBand N).card :=
  t.finite_bound h (by decide)

#print axioms cost
#print axioms Certificate.power
#print axioms Certificate.count
#print axioms Certificate.finite_bound
#print axioms Certificate.merge
#print axioms Certificate.finite_k4
#print axioms Certificate.finite_k3
end CollatzLocal.Narrow.RangePlus
end
