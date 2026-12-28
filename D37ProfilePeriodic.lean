module
public import D37ProfileData
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

set_option maxHeartbeats 600000
variable {c : Config} {T : Nat → Nat}

structure Checked (p : Config) (v : Nat → Nat) : Prop where
  npos : 0 < p.n
  nmod : p.n % 3 = 0
  floorpos : 0 < p.vf
  maxpos : 0 < p.vmax
  tests : block p v 0 p.n = true

theorem Checked.atRaw (h : Checked c T) {x : Nat} (hx : x < c.n) (hd : x % 3 ≠ 0) :
    c.vf ≤ T x ∧ T x ≤ c.vmax ∧ row c T x = true := by
  have hm := (block_iff c T _ _).mp h.tests x (by omega) (by omega)
  simp only [atRow, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hd,
    false_or] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2⟩

theorem Checked.mod_row (h : Checked c T) {x : Nat} (hu : x%3 ≠ 0) : x%c.n%3 ≠ 0 := by
  rwa [Nat.mod_mod_of_dvd x (Nat.dvd_of_mod_eq_zero h.nmod)]

theorem Checked.bounds (h : Checked c T) {x : Nat} (hu : x%3 ≠ 0) :
    c.vf ≤ raw c T x ∧ raw c T x ≤ c.vmax := by
  have hm := h.atRaw (Nat.mod_lt x h.npos) (h.mod_row hu)
  exact ⟨hm.1, hm.2.1⟩

theorem raw_shift (c : Config) (T : Nat → Nat) (x k : Nat) :
    raw c T (x+k*c.n) = raw c T x := by
  simp [raw,Nat.add_mul_mod_self_right]

theorem lower_shift (h : Checked c T) (x k : Nat) :
    readLower c T (x+k*c.n) = readLower c T x := by
  have hm : (x+k*c.n)%3=x%3 := by simp [Nat.add_mod, Nat.mul_mod, h.nmod]
  unfold readLower
  rw [hm, raw_shift, show 4*(x+k*c.n)+1=4*x+1+(4*k)*c.n by
      rw [Nat.mul_add, Nat.mul_assoc]; omega, raw_shift]

theorem numerator_shift (h : Checked c T) (x k : Nat) :
    numerator c T (x+3*(k*c.n)) = numerator c T x := by
  unfold numerator
  rw [show (x+3*(k*c.n))%3=x%3 by omega,
      show (x+3*(k*c.n))/3=x/3+k*c.n by omega,
      show 4*(x/3+k*c.n)+1=4*(x/3)+1+(4*k)*c.n by
        rw [Nat.mul_add, Nat.mul_assoc]; omega,
      show 2*(x/3+k*c.n)+1=2*(x/3)+1+(2*k)*c.n by
        rw [Nat.mul_add, Nat.mul_assoc]; omega,lower_shift h,lower_shift h]

theorem den_shift (h : Checked c T) (m x k : Nat) :
    den c T m (x+3*(k*c.n)) = den c T m x := by
  induction m generalizing x k with
  | zero => rfl
  | succ m ih =>
    rw [den, den, numerator_shift h,
        show 4*(x+3*(k*c.n))+1=4*x+1+3*((4*k)*c.n) by
          rw [Nat.mul_assoc 4 k]; omega, ih]

theorem val_shift (h : Checked c T) (x k : Nat) :
    val c T (x+3*(k*c.n)) = val c T x := by
  unfold val
  rw [den_shift h, ← Nat.mul_assoc, raw_shift]

theorem step_row (h : Checked c T) (x : Nat) (hx : row c T x = true) :
    row c T (x+c.n) = true := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  rw [show x+c.n+c.n=x+2*c.n by omega,
      show x+c.n+2*c.n=x+3*(1*c.n) by omega, den_shift h, val_shift h]
  omega

theorem Checked.anyRow (h : Checked c T) {x : Nat} (hu : x%3 ≠ 0) :
    row c T x = true := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x < c.n
    · exact (h.atRaw hx hu).2.2
    · have hn := h.npos
      have hm := h.nmod
      have he : x-c.n+c.n=x := by omega
      exact he ▸ step_row h (x-c.n) (ih _ (by omega) (by omega))

#print axioms Checked.bounds
#print axioms Checked.anyRow
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end

