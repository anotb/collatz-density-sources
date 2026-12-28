module

public import Level.Five.ClockCount

/-!
# Integer transfer for a general rational exponent

At height x, charge weight v against d distinct descendants.
The exponents m and n and the common price denominator D remain
symbolic. All operations compare natural numbers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

def Estimate (m n X C x v d : ℕ) : Prop :=
  X^m * v^n ≤ C * x^m * d^n

namespace Estimate

variable {m n X C x z v u d e w a b p D : ℕ}

theorem reprice (h : Estimate m n X C z v d) (hb : 0 < b) (hs : b*z ≤ a*x)
    (hp : p^n * a^m ≤ D^n * b^m) :
    Estimate m n X C x (p*v) (D*d) := by
  unfold Estimate at h ⊢
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hb m)
  calc
    _ = b^m * (X^m * v^n) * p^n := by rw [mul_pow]; ring
    _ ≤ b^m * (C * z^m * d^n) * p^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = C * (b*z)^m * d^n * p^n := by rw [mul_pow]; ring
    _ ≤ C * (a*x)^m * d^n * p^n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs m)))
    _ = p^n * a^m * (C * x^m * d^n) := by rw [mul_pow]; ring
    _ ≤ D^n * b^m * (C * x^m * d^n) := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [mul_pow]; ring

private theorem add_left (h : Estimate m n X C x v d) (hv : 0 < v)
    (hd : u*d ≤ v*e) : Estimate m n X C x (v+u) (d+e) := by
  have he : (v+u)*d ≤ v*(d+e) := by
    rw [add_mul, mul_add]
    exact Nat.add_le_add_left hd _
  unfold Estimate at h ⊢
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hv n)
  calc
    _ = X^m * v^n * (v+u)^n := by rw [mul_right_comm]
    _ ≤ C * x^m * d^n * (v+u)^n := Nat.mul_le_mul_right _ h
    _ = C * x^m * ((v+u)*d)^n := by rw [mul_pow, mul_right_comm, mul_assoc]
    _ ≤ C * x^m * (v*(d+e))^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he n)
    _ = _ := by rw [mul_pow, ← mul_assoc, mul_right_comm]

/-- Pick the smaller count-to-weight ratio. Zero weights are harmless. -/
theorem join (h : Estimate m n X C x v (D*d)) (k : Estimate m n X C x u (D*e)) :
    Estimate m n X C x (v+u) (D*(d+e)) := by
  rw [mul_add]
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · unfold Estimate at k ⊢
    rw [zero_add]
    exact k.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left ..) n))
  rcases le_total (u*(D*d)) (v*(D*e)) with hd | he
  · exact h.add_left hv hd
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · exact h.add_left hv (by rw [zero_mul]; exact Nat.zero_le _)
  rw [add_comm v u, add_comm (D*d)]
  exact k.add_left hu he

theorem collect (h : Estimate m n X C x v (D*d)) (hD : 0 < D) (hw : D*w ≤ v) :
    Estimate m n X C x w d := by
  unfold Estimate at h ⊢
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hD n)
  calc
    _ = X^m * (D*w)^n := by rw [mul_pow, mul_left_comm]
    _ ≤ X^m * v^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw n)
    _ ≤ C * x^m * (D*d)^n := h
    _ = _ := by rw [mul_pow, mul_left_comm]

theorem stop {B L t : ℕ} (hs : X ≤ 2^B*x) (hw : w ≤ 2^L*t) :
    Estimate m n X (2^(B*m+L*n) * t^n) x w 1 := by
  unfold Estimate
  calc
    _ ≤ (2^B*x)^m * (2^L*t)^n :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hs m) (Nat.pow_le_pow_left hw n)
    _ = _ := by rw [one_pow, mul_one, mul_pow, mul_pow, pow_add, pow_mul, pow_mul]; ring

theorem root {N B L t : ℕ} (h : Estimate m n (3*N) (2^B * t^n) x t d)
    (ht : 0 < t) (hc : 2^B * x^m ≤ 2^L * 3^m) : N^m ≤ 2^L * d^n := by
  unfold Estimate at h
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^m * t^n)
  calc
    _ = (3*N)^m * t^n := by rw [mul_pow]; ring
    _ ≤ 2^B * t^n * x^m * d^n := h
    _ = 2^B * x^m * (t^n * d^n) := by ring
    _ ≤ (2^L * 3^m) * (t^n * d^n) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end Estimate

/-- Every pair of exponents and every cutoff can use the same interpolation. -/
theorem interpolate {m k C d N B P : ℕ} (hn : 0 < m+k)
    (hg : N^m ≤ 2^C * d^(m+k)) (hN : N ≤ 2^B) (hb : B*k+C ≤ (m+k)*P) :
    N ≤ 2^P*d := by
  apply (Nat.pow_le_pow_iff_left hn.ne').mp
  calc
    N^(m+k) = N^k * N^m := by rw [pow_add,mul_comm]
    _ ≤ (2^B)^k * (2^C * d^(m+k)) := Nat.mul_le_mul (Nat.pow_le_pow_left hN k) hg
    _ = 2^(B*k+C) * d^(m+k) := by rw [pow_add 2 (B*k) C,pow_mul,mul_assoc]
    _ ≤ 2^((m+k)*P) * d^(m+k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)
    _ = _ := by rw [Nat.mul_comm (m+k) P, pow_mul, mul_pow]

#print axioms Estimate.reprice
#print axioms Estimate.join
#print axioms Estimate.collect
#print axioms Estimate.stop
#print axioms Estimate.root
#print axioms interpolate
end CollatzLocal.Narrow.Renew
end
