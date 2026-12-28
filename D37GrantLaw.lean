module
public import D37GrantRaw
public import D37FrugalJudge

/-! The price is an upper bound for the sixteenth power even when some
binary updates are skipped. All estimates are on natural numbers. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (R up ceilDiv)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 5000

namespace Law

theorem ceil_up (a b : ℕ) (hb : 0 < b) : a ≤ (1+a/b)*b := by
  have h := Nat.mod_add_div a b
  have h' := Nat.mod_lt a hb
  rw [Nat.mul_comm] at h
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem step_size (k y : ℕ) : (2^k+1)*y ≤ 2^k*(y+bump k y) := by
  have ht := Nat.mod_lt (y+(2^k-1)) (by positivity : 0 < 2^k)
  have hm := Nat.mod_add_div (y+(2^k-1)) (2^k)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
  unfold bump
  omega

theorem discount (k : ℕ) :
    (2^k)^16 * 2^32 ≤ (2^32 - loss k) * (2^k+1)^16 := by
  have hh := ceil_up ((2^k)^16 * 2^32) ((2^k+1)^16) (by positivity)
  rw [loss]
  by_cases h : 1 + (2^k)^16 * 2^32 / (2^k+1)^16 ≤ 2^32
  · rw [Nat.sub_sub_self h]
    exact hh
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h), Nat.sub_zero,
        Nat.mul_comm (2^32)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 16)

theorem paid (k c : ℕ) : (2^32 - loss k)*c ≤ down k c * 2^32 := by
  rw [down,Nat.sub_mul,Nat.sub_mul,Nat.mul_comm c]
  exact Nat.sub_le_sub_left (Nat.div_mul_le_self _ _) _

theorem price_step (k c : ℕ) : c * (2^k)^16 ≤ down k c * (2^k+1)^16 := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^32)
  calc
    _ = c * ((2^k)^16 * 2^32) := Nat.mul_assoc _ _ _
    _ ≤ c * ((2^32 - loss k) * (2^k+1)^16) := Nat.mul_le_mul_left _ (discount k)
    _ = (2^32 - loss k)*c * (2^k+1)^16 := by ac_rfl
    _ ≤ down k c * 2^32 * (2^k+1)^16 := Nat.mul_le_mul_right _ (paid k c)
    _ = _ := by ac_rfl

theorem potential (k c y : ℕ) : c * y^16 ≤ down k c * (y+bump k y)^16 := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (2^k)^16)
  calc
    _ = c * (2^k)^16 * y^16 := by ac_rfl
    _ ≤ down k c * (2^k+1)^16 * y^16 := Nat.mul_le_mul_right _ (price_step k c)
    _ = down k c * ((2^k+1)*y)^16 := by rw [mul_pow,Nat.mul_assoc]
    _ ≤ down k c * (2^k*(y+bump k y))^16 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (step_size k y) 16)
    _ = _ := by rw [mul_pow]; ac_rfl

/-- Every branch preserves the upper barrier. In the result we immediately
enlarge the last y to the barrier, so the recursion needs no extra output. -/
theorem carry (den i y c : ℕ) (hy : y ≤ den) :
    c * y^16 ≤ scalar den i y c * den^16 := by
  induction i generalizing y c with
  | zero =>
    rw [scalar]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 16)
  | succ i ih =>
    rw [scalar]
    split
    · rename_i h
      exact (potential _ c y).trans (ih _ _ h)
    · exact ih _ _ hy

theorem power {x d : ℕ} (hd : 0 < d) (hx : x+d-1 ≤ upperBase*d) :
    (ceilDiv x d)^16 ≤ cost x d * R^15 := by
  have hu : upperBase^16 ≤ upperCost * R^15 :=
    ceil_up _ _ (by decide +kernel : 0 < R^15)
  have hl : ceilDiv x d * d ≤ x+d-1 := Nat.div_mul_le_self _ _
  have hi := carry (upperBase*d) 23 (x+d-1) upperCost hx
  apply Nat.le_of_mul_le_mul_right _ (by
    have hp : 0 < upperBase := by decide
    exact Nat.pow_pos (Nat.mul_pos hp hd) : 0 < (upperBase*d)^16)
  calc
    _ = upperBase^16 * (ceilDiv x d * d)^16 := by rw [mul_pow,mul_pow,Nat.mul_left_comm]
    _ ≤ (upperCost * R^15) * (x+d-1)^16 := Nat.mul_le_mul hu (Nat.pow_le_pow_left hl 16)
    _ = upperCost * (x+d-1)^16 * R^15 := by ac_rfl
    _ ≤ cost x d * (upperBase*d)^16 * R^15 := Nat.mul_le_mul_right _ hi
    _ = _ := by ac_rfl

theorem finish {z c : ℕ} (hv : z^16 ≤ c*R^15) (hc : c ≤ 3*R) :
    up z 16 ≤ c+45 := by
  have hz : 64*z ≤ 69*R := by
    have hm : z^16 ≤ 289406976^16 :=
      hv.trans ((Nat.mul_le_mul_right _ hc).trans (by decide +kernel))
    have ht := (Nat.pow_le_pow_iff_left (by decide : (16:ℕ) ≠ 0)).mp hm
    unfold R
    omega
  have h := roundup hz 16
  rw [fee16] at h
  apply Nat.le_of_mul_le_mul_right _ (by decide +kernel : 0 < R^16)
  calc
    _ ≤ R*z^16 + 45*R^16 := h
    _ ≤ R*(c*R^15) + 45*R^16 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hv) _
    _ = _ := by ring

end Law

theorem cost_ok {x d : ℕ} (hd : 0 < d) (hx : x+d-1 ≤ upperBase*d)
    (h : cost x d ≤ 3*R) : up (ceilDiv x d) 16 ≤ cost x d + 45 :=
  Law.finish (Law.power hd hx) h

#print axioms Law.potential
#print axioms Law.carry
#print axioms Law.power
#print axioms cost_ok

end CollatzLocal.Frugal.Gain
end
