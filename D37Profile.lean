module
public import D37ProfilePeriodic
public import D37PruneBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

/-- Prove a rational lower approximation by one integer power comparison. -/
theorem rpow_lower (p q u v l d : ℕ) (hq : 0 < q) (hv : 0 < v) (hd : 0 < d)
    (h : l^q * v^p ≤ d^q * u^p) :
    (l:ℝ)/d ≤ ((u:ℝ)/v)^((p:ℝ)/q) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hq.ne').mp
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hq'.ne',
      Real.rpow_natCast, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm ((u:ℝ)^p)]
  exact_mod_cast h

theorem root_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n) (hy : 0 ≤ y)
    (h : x * n = m) (hp : (2:ℝ)^m ≤ y^n) : (2:ℝ)^x ≤ y := by
  apply (pow_le_pow_iff_left₀ (by positivity) hy hn.ne').mp
  rw [← Real.rpow_mul_natCast (by norm_num), h, Real.rpow_natCast]
  exact hp

theorem alpha_primary : ((2:ℝ)^(646756/10^8:ℝ))^16 * 749566597 ≤ 3*268435456 := by
  have hA : (2:ℝ)^(439/1250:ℝ) ≤ 1275621218072/10^12 := by
    apply root_upper 439 1250 (by decide) (by positivity) (by norm_num)
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel :
      (2:ℕ)^439 * (10^12)^1250 ≤ 1275621218072^1250)
  have hB : (2:ℝ)^((646756/10^8:ℝ)*16) ≤ 1074362578697/10^12 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : (1250:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),
        show (646756/10^8:ℝ)*16*(1250:ℕ)=(129:ℕ)+(439/1250:ℝ) by norm_num,
        Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (2:ℝ)^129)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (2:ℕ)^129 * 1275621218072 * (10^12)^1250 ≤
                          1074362578697^1250 * 10^12)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp only [Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right hB (by norm_num : (0:ℝ) ≤ 749566597)).trans ?_
  norm_num

#print axioms rpow_lower
#print axioms alpha_primary

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end


/-! Price -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

structure Rate (c : Config) (s α : ℝ) : Prop where
  nonneg : 0 ≤ s
  Lpos : 0 < c.L
  A : (c.a:ℝ)/R ≤ ((1:ℝ)/4)^s
  B : (c.b:ℝ)/R ≤ ((3:ℝ)/2)^s
  G : (c.g:ℝ)/R ≤ ((3:ℝ)/4)^s
  peak : ((2:ℝ)^α * R / c.L)^16 * c.peak ≤ 3*R

variable {c : Config} {T : ℕ → ℕ} {s α : ℝ}

theorem ceilDiv_spec {x y : ℕ} (hy : 0 < y) :
    (x:ℝ) ≤ ceilDiv x y * (y:ℝ) := by
  have lt := Nat.mod_lt (x+y-1) hy
  have hh := Nat.mod_add_div (x+y-1) y
  rw [Nat.mul_comm] at hh
  have hn : x ≤ ceilDiv x y * y := by unfold ceilDiv; omega
  exact_mod_cast hn

theorem Rpos : 0 < (R:ℝ) := by norm_num [R]

theorem up_lower (z k : ℕ) : ((z:ℝ)/R)^k * R ≤ up z k := by
  induction k with
  | zero => simp [up]
  | succ k ih =>
    rw [up,pow_succ,mul_assoc,div_mul_cancel₀ _ Rpos.ne']
    apply le_of_mul_le_mul_right _ Rpos
    have h := ceilDiv_spec (x := up z k*z) (y := R) (by decide)
    rw [Nat.cast_mul] at h
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (z:ℝ))).trans h

theorem val_lower (h : Rate c s α) {x : ℕ} (hd : 0 < den c T 20 x) :
    ((2:ℝ)^α * raw c T x / den c T 20 x)^16 * (R:ℝ) ≤
     ((2:ℝ)^α * R / c.L)^16 * val c T x := by
  let z := ceilDiv (c.L*raw c T x) (den c T 20 x)
  have hc : 0 < (c.L:ℝ) := by exact_mod_cast h.Lpos
  have hp : 0 < (den c T 20 x:ℝ) := by exact_mod_cast hd
  have hh := ceilDiv_spec (x := c.L*raw c T x) hd
  rw [Nat.cast_mul] at hh
  have hu : (raw c T x:ℝ) / den c T 20 x ≤ (z:ℝ)/c.L := by
    rw [div_le_div_iff₀ hp hc, mul_comm]
    exact hh
  have hm : (2:ℝ)^α * raw c T x / den c T 20 x ≤
      ((2:ℝ)^α * R / c.L) * (z/R) := by
    rw [mul_div_assoc]
    have hq := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^α)
    refine hq.trans_eq ?_
    rw [← mul_div_assoc, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ Rpos.ne']
  have hpw := pow_le_pow_left₀ (by positivity) hm 16
  rw [mul_pow] at hpw
  exact (mul_le_mul_of_nonneg_right hpw Rpos.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (up_lower z 16) (by positivity))

theorem row_price (ha : Rate c s α) (hc : Checked c T) {x : ℕ} (hx : x%3 ≠ 0) :
    0 < den c T 20 x ∧
    ((2:ℝ)^α * raw c T x / den c T 20 x)^16 +
    ((2:ℝ)^α * raw c T (x+c.n) / den c T 20 (x+c.n))^16 +
    ((2:ℝ)^α * raw c T (x+2*c.n) / den c T 20 (x+2*c.n))^16 ≤ 3 := by
  have hr := hc.anyRow hx
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,hv⟩ := hr
  have ht : (val c T x:ℝ) + val c T (x+c.n) + val c T (x+2*c.n) ≤ c.peak := by
    exact_mod_cast hv
  refine ⟨h₀, le_of_mul_le_mul_right ?_ Rpos⟩
  rw [add_mul, add_mul]
  refine (add_le_add (add_le_add (val_lower ha h₀) (val_lower ha h₁)) (val_lower ha h₂)).trans ?_
  rw [← mul_add, ← mul_add]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans ha.peak

#print axioms ceilDiv_spec
#print axioms up_lower
#print axioms val_lower
#print axioms row_price

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end

/-! Ray -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

open Finset

def child (c : Config) (s : ℝ) (T : ℕ → ℕ) (z : ℕ) : ℝ :=
  if z % 3 = 0 then ((1:ℝ)/4)^s * raw c T (4*z+1) else raw c T z

def v (c : Config) (s : ℝ) (T : ℕ → ℕ) (x : ℕ) : ℝ :=
  if x%3 = 1 then (2:ℝ)^(-s) * child c s T (4*(x/3)+1)
  else if x%3 = 2 then child c s T (2*(x/3)+1) else 0

def profile (c : Config) (s : ℝ) (T : ℕ → ℕ) (x : ℕ) := v c s T x / c.vmax

def ray (s : ℝ) (V : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, z => V z + ((1:ℝ)/4)^s * ray s V k (4*z+1)

def term (s : ℝ) (V : ℕ → ℝ) (x i : ℕ) : ℝ :=
  if (2^(i+1)*x)%3=1 then
    ((3:ℝ)/2^(i+1))^s * V ((2^(i+1)*x-1)/3) else 0

def transfer (s : ℝ) (V : ℕ → ℝ) (x : ℕ) : ℝ := ∑ i ∈ range 42, term s V x i

variable {c : Config} {T : ℕ → ℕ} {s α : ℝ}

theorem child_nn (c : Config) (s : ℝ) (T : ℕ → ℕ) (x : ℕ) : 0 ≤ child c s T x := by
  unfold child
  split <;> positivity

theorem v_nn (c : Config) (s : ℝ) (T : ℕ → ℕ) (x : ℕ) : 0 ≤ v c s T x := by
  unfold v
  split
  · exact mul_nonneg (by positivity) (child_nn _ _ _ _)
  · split
    · exact child_nn _ _ _ _
    · exact le_rfl

theorem child_bound (hc : Checked c T) (ha : Rate c s α) (x : ℕ) :
    0 < child c s T x ∧ child c s T x ≤ c.vmax := by
  have aux (y : ℕ) (hy : y%3 ≠ 0) :
      0 < (raw c T y:ℝ) ∧ (raw c T y:ℝ) ≤ c.vmax := by
    obtain ⟨hm,hq⟩ := hc.bounds hy
    exact ⟨by exact_mod_cast lt_of_lt_of_le hc.floorpos hm, by exact_mod_cast hq⟩
  unfold child
  split
  · rename_i he
    obtain ⟨hp,hm⟩ := aux (4*x+1) (by omega)
    have hh : ((1:ℝ)/4)^s ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) ha.nonneg
    exact ⟨by positivity, (mul_le_of_le_one_left hp.le hh).trans hm⟩
  · exact aux _ (by assumption)

theorem lobound (ha : Rate c s α) (z : ℕ) :
    (readLower c T z:ℝ) ≤ child c s T z := by
  unfold readLower child
  split
  · have h : ((c.a * raw c T (4*z+1) / R:ℕ):ℝ) ≤
        (c.a:ℝ)/R * raw c T (4*z+1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Rpos]
      exact_mod_cast Nat.div_mul_le_self (c.a * raw c T (4*z+1)) R
    exact h.trans (mul_le_mul_of_nonneg_right ha.A (by positivity))
  · exact le_rfl

theorem weighted_q (s : ℝ) :
    ((3:ℝ)/2)^s * (2:ℝ)^(-s) = ((3:ℝ)/4)^s := by
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv,
      ← Real.div_rpow (by norm_num) (by norm_num)]
  norm_num

theorem num_lower (ha : Rate c s α) (z : ℕ) :
    (numerator c T z:ℝ) / R ≤ ((3:ℝ)/2)^s * v c s T z := by
  unfold numerator v
  split
  · rw [Nat.cast_mul, ← div_mul_eq_mul_div, ← mul_assoc, weighted_q]
    exact mul_le_mul ha.G (lobound ha _) (by positivity) (by positivity)
  · split
    · rw [Nat.cast_mul, ← div_mul_eq_mul_div]
      exact mul_le_mul ha.B (lobound ha _) (by positivity) (by positivity)
    · simp

theorem den_lower (ha : Rate c s α) (m z : ℕ) :
    (den c T m z:ℝ) ≤ ((3:ℝ)/2)^s * ray s (v c s T) m z := by
  induction m generalizing z with
  | zero => simp [den,ray]
  | succ m ih =>
    let u := 4*z+1
    let X := numerator c T z + c.a * den c T m u
    have h : ((X/R:ℕ):ℝ) ≤ X / (R:ℝ) := by
      rw [le_div_iff₀ Rpos]; exact_mod_cast Nat.div_mul_le_self X R
    apply h.trans
    unfold X u
    rw [Nat.cast_add,Nat.cast_mul,add_div, ← div_mul_eq_mul_div,ray,mul_add,
        mul_left_comm (((3:ℝ)/2)^s) (((1:ℝ)/4)^s)]
    exact add_le_add (num_lower ha z) (mul_le_mul ha.A (ih _) (by positivity) (by positivity))

theorem ray_step {V : ℕ → ℝ} (hv : ∀ z, 0 ≤ V z) (m z : ℕ) :
    ray s V m z ≤ ray s V (m+1) z := by
  induction m generalizing z with
  | zero => simpa [ray] using hv z
  | succ m ih =>
    change V z + ((1:ℝ)/4)^s * ray s V m (4*z+1) ≤
      V z + ((1:ℝ)/4)^s * ray s V (m+1) (4*z+1)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (by positivity))

#print axioms den_lower
#print axioms child_bound
#print axioms ray_step

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end

/-! Pair -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

open Finset

theorem term_pair (s : ℝ) (V : ℕ → ℝ) (x i d : ℕ) (hd : d ≤ 1)
    (hm : 2^(i+d+1)*x%3=1) :
    term s V x i + term s V x (i+1) =
      ((3:ℝ)/2^(i+d+1))^s * V ((2^(i+d+1)*x-1)/3) := by
  have h2 : 2^(i+1+1)*x = 2*(2^(i+1)*x) := by rw [pow_succ]; ring
  have ho : d = 0 ∨ d = 1 := by omega
  rcases ho with rfl | rfl
  · simp only [Nat.add_zero] at hm ⊢
    have hn : 2^(i+1+1)*x%3 ≠ 1 := by omega
    simp only [term, ite_eq_left hm, ite_eq_right hn, add_zero]
  · have hn : 2^(i+1)*x%3 ≠ 1 := by omega
    simp only [term, ite_eq_right hn, ite_eq_left hm, zero_add]

theorem expand (s : ℝ) (V : ℕ → ℝ) (x k i d : ℕ) (hd : d ≤ 1)
    (hm : 2^(i+d+1)*x%3=1) :
    (∑ j ∈ range (2*k), term s V x (i+j)) =
      ((3:ℝ)/2^(i+d+1))^s * ray s V k ((2^(i+d+1)*x-1)/3) := by
  induction k generalizing i with
  | zero => simp [ray]
  | succ k ih =>
    have he : i+2+d+1=i+d+1+2 := by omega
    have h4 : 2^(i+2+d+1)*x=4*(2^(i+d+1)*x) := by rw [he,pow_add]; ring
    have hh : (2^(i+2+d+1)*x-1)/3=4*((2^(i+d+1)*x-1)/3)+1 := by omega
    have hw : ((3:ℝ)/2^(i+2+d+1))^s=((3:ℝ)/2^(i+d+1))^s*((1:ℝ)/4)^s := by
      rw [← Real.mul_rpow (by positivity) (by positivity),he,pow_add,
          div_mul_div_comm, mul_one]
      norm_num
    have hi := ih (i+2) (by omega)
    rw [Nat.mul_succ, sum_range_succ', sum_range_succ']
    have hsum : (∑ j ∈ range (2*k), term s V x (i+(j+1+1))) =
        ∑ j ∈ range (2*k), term s V x (i+2+j) := by
      apply sum_congr rfl
      intro j _
      rw [show i+(j+1+1) = i+2+j by omega]
    have hry (u : ℕ) : ray s V (k+1) u = V u + ((1:ℝ)/4)^s * ray s V k (4*u+1) := rfl
    rw [hsum,hi,hw,hh,hry,mul_add]
    rw [← term_pair s V x i d hd hm, Nat.zero_add, Nat.add_zero]
    ring

theorem unscale (s : ℝ) (V : ℕ → ℝ) (x : ℕ) (m : ℝ) :
    transfer s (fun y => V y/m) x = transfer s V x / m := by
  unfold transfer
  rw [sum_div]
  refine sum_congr rfl ?_
  intro i _
  unfold term
  split
  · rw [mul_div_assoc]
  · exact (zero_div m).symm

theorem pair (s : ℝ) (V : ℕ → ℝ) (x d z : ℕ) (hd : d ≤ 1)
    (h : 2^(d+1)*x=3*z+1) :
    transfer s V x = ((3:ℝ)/2^(d+1))^s * ray s V 21 z := by
  have hu : 2^(0+d+1)*x%3=1 := by rw [Nat.zero_add,h]; omega
  have hl := expand s V x 21 0 d hd hu
  simp only [Nat.zero_add, show 2*21=(42:ℕ) from rfl] at hl
  rw [show (2^(d+1)*x-1)/3=z by omega] at hl
  exact hl

#print axioms expand
#print axioms unscale
#print axioms pair

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end


/-! Row -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

open Finset
variable {c : Config} {T : ℕ → ℕ} {s α : ℝ}

def canon (z : ℕ) := if z%3=0 then 4*z+1 else z
def stride (z : ℕ) := if z%3=0 then 4 else 1
def fee (c : Config) (T : ℕ → ℕ) (α : ℝ) (z : ℕ) : ℝ :=
  ((2:ℝ)^α * raw c T z / den c T 20 z)^16

theorem canon_unit (z : ℕ) : canon z%3 ≠ 0 := by
  unfold canon; split <;> omega

theorem flow_row (hc : Checked c T) (ha : Rate c s α) (z : ℕ) :
    0 < ((3:ℝ)/2)^s * ray s (v c s T) 21 z ∧
    ((2:ℝ)^α * child c s T z / (((3:ℝ)/2)^s * ray s (v c s T) 21 z))^16 ≤
      fee c T α (canon z) := by
  have hd : 0 < (den c T 20 (canon z):ℝ) := by
    exact_mod_cast (row_price ha hc (canon_unit z)).1
  have aux {p : ℝ} (hp : (den c T 20 (canon z):ℝ) ≤ p) :
      0 < p ∧ ((2:ℝ)^α * raw c T (canon z) / p)^16 ≤ fee c T α (canon z) := by
    have hpos := hd.trans_le hp
    exact ⟨hpos, pow_le_pow_left₀ (by positivity)
      (div_le_div₀ (by positivity) le_rfl hd hp) 16⟩
  have hp := den_lower (T:=T) ha 20 (canon z)
  by_cases hz : z%3=0
  · obtain ⟨h1,h2⟩ := aux hp
    have hry : ray s (v c s T) 21 z = v c s T z +
        ((1:ℝ)/4)^s * ray s (v c s T) 20 (4*z+1) := rfl
    rw [hry]
    have hv : v c s T z = 0 := by
      have h1 : z%3 ≠ 1 := by omega
      have h2 : z%3 ≠ 2 := by omega
      simp [v,h1,h2]
    have hw : child c s T z = ((1:ℝ)/4)^s * raw c T (canon z) := by
      simp [child,canon,hz]
    rw [hv, zero_add,hw,show 4*z+1=canon z by simp [canon,hz],
        mul_left_comm (((3:ℝ)/2)^s),mul_left_comm ((2:ℝ)^α),
        mul_div_mul_left _ _ (by positivity : ((1:ℝ)/4)^s ≠ 0)]
    exact ⟨mul_pos (by positivity) h1,h2⟩
  · have ht := hp.trans (mul_le_mul_of_nonneg_left
      (ray_step (s:=s) (v_nn c s T) 20 (canon z)) (by positivity))
    simpa only [child,canon,ite_eq_right hz] using aux ht

theorem fee_periodic (hc : Checked c T) (α : ℝ) (z k : ℕ) :
    fee c T α (z+3*(k*c.n)) = fee c T α z := by
  unfold fee
  rw [den_shift hc,← Nat.mul_assoc,raw_shift]

theorem fee_sum (hc : Checked c T) (ha : Rate c s α)
    (z t : ℕ) (hz : z%3 ≠ 0) (ht : t%3 ≠ 0) :
    (∑ j ∈ range 3, fee c T α (z+t*j*c.n)) ≤ 3 := by
  have h (i : ℕ) : fee c T α (z+i*c.n)=fee c T α (z+i%3*c.n) := by
    have he : z+i*c.n=z+i%3*c.n+3*(i/3*c.n) := by
      rw [← Nat.mul_assoc 3, Nat.add_assoc, ← Nat.add_mul, Nat.mod_add_div]
    exact he ▸ fee_periodic hc α (z+i%3*c.n) (i/3)
  have hr : fee c T α z + fee c T α (z+c.n) + fee c T α (z+2*c.n) ≤ 3 :=
    (row_price ha hc hz).2
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add,
      Nat.mul_zero, Nat.zero_mul, Nat.add_zero,Nat.mul_one,h t,h (t*2)]
  rcases (show t%3=1 ∨ t%3=2 by omega) with h1|h1
  · rw [h1, Nat.one_mul,show t*2%3=2 by omega]
    exact hr
  · rw [h1,show t*2%3=1 by omega,Nat.one_mul]
    linarith only [hr]

theorem price_pair (hc : Checked c T) (ha : Rate c s α)
    {x d z : ℕ} (hd : d ≤ 1) (hz : 2^(d+1)*x=3*z+1)
    (hV : v c s T x = (2:ℝ)^(-(d:ℝ)*s) * child c s T z) :
    0 < transfer s (profile c s T) x ∧
    ((2:ℝ)^α * profile c s T x / transfer s (profile c s T) x)^16 ≤
      fee c T α (canon z) := by
  have hp : 0 < (c.vmax:ℝ) := by exact_mod_cast hc.maxpos
  have hq : 0 < (2:ℝ)^(-(d:ℝ)*s) := by positivity
  have he : ((3:ℝ)/2^(d+1))^s = (2:ℝ)^(-(d:ℝ)*s) * ((3:ℝ)/2)^s := by
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · norm_num
    · norm_num
      rw [mul_comm,weighted_q]
  obtain ⟨h1,h2⟩ := flow_row hc ha z
  unfold profile
  rw [unscale,pair s _ x d z hd hz,he,hV,mul_assoc]
  constructor
  · exact div_pos (mul_pos hq h1) hp
  · rw [← mul_div_assoc,div_div_div_cancel_right₀ hp.ne',mul_left_comm,
        mul_div_mul_left _ _ hq.ne']
    exact h2

#print axioms flow_row
#print axioms fee_sum
#print axioms price_pair

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end


/-! Moment -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

open Finset
variable {c : Config} {T : ℕ → ℕ} {s α : ℝ}

def gapIndex (x : ℕ) := if x%3=1 then 1 else 0
def first (x : ℕ) := if x%3=1 then 4*(x/3)+1 else 2*(x/3)+1
theorem representation {x : ℕ} (hx : x%3 ≠ 0) :
    gapIndex x ≤ 1 ∧ 2^(gapIndex x+1) * x = 3 * first x + 1 ∧
    v c s T x = (2:ℝ)^(-((gapIndex x):ℝ)*s) * child c s T (first x) := by
  unfold gapIndex first v
  split
  · norm_num; omega
  · have hh : x%3=2 := by omega
    rw [ite_eq_left hh]
    norm_num; omega

theorem point (hc : Checked c T) (ha : Rate c s α) {x : ℕ} (hx : x%3 ≠ 0) :
    0 < transfer s (profile c s T) x ∧
    ((2:ℝ)^α * profile c s T x / transfer s (profile c s T) x)^16 ≤
      fee c T α (canon (first x)) := by
  obtain ⟨h1,h2,h3⟩ := representation (c:=c) (s:=s) (T:=T) hx
  exact price_pair hc ha h1 h2 h3

theorem lift_first (c : Config) (x j : ℕ) :
    first (x+3*c.n*j) = first x + (2^(gapIndex x+1))*j*c.n := by
  have hm : (x+3*c.n*j)%3=x%3 := by rw [Nat.mul_assoc];omega
  have hu : (x+3*c.n*j)/3=x/3+c.n*j := by rw [Nat.mul_assoc];omega
  unfold first gapIndex
  rw [hm,hu]
  split <;> ring

theorem lift_child (hc : Checked c T) (z j : ℕ) :
    child c s T (z+j*c.n)=child c s T z ∧
    canon (z+j*c.n)=canon z+stride z*j*c.n := by
  have hm : (z+j*c.n)%3=z%3 := by simp [Nat.add_mod, Nat.mul_mod, hc.nmod]
  unfold child canon stride
  rw [hm,raw_shift,show 4*(z+j*c.n)+1=4*z+1+4*j*c.n by ring,raw_shift]
  split <;> simp

theorem lift_profile (hc : Checked c T) {x : ℕ} (hx : x%3 ≠ 0) (j : ℕ) :
    profile c s T (x+3*c.n*j) = profile c s T x := by
  have hm : (x+3*c.n*j)%3=x%3 := by rw [Nat.mul_assoc];omega
  have hu : (x+3*c.n*j)%3 ≠ 0 := by omega
  unfold profile
  rw [(representation hu).2.2, (representation hx).2.2, lift_first,
      (lift_child hc _ _).1, gapIndex, gapIndex, hm]

theorem moment (ha : Rate c s α) (hc : Checked c T) {x : ℕ} (hx : x%3 ≠ 0) :
    (∑ j ∈ range 3,
       ((2:ℝ)^α * profile c s T x / transfer s (profile c s T) (x+3*c.n*j))^16) ≤ 3 := by
  let r := stride (first x) * 2^(gapIndex x+1)
  have h : r%3 ≠ 0 := by
    unfold r stride gapIndex
    split <;> split <;> decide
  refine le_trans ?_ (fee_sum hc ha (canon (first x)) r (canon_unit _) h)
  apply sum_le_sum
  intro j _
  have hx' : (x+3*c.n*j)%3 ≠ 0 := by rw [Nat.mul_assoc]; omega
  have hu := (point hc ha hx').2
  rw [lift_profile hc hx, lift_first, (lift_child (s:=s) hc _ _).2,← Nat.mul_assoc (stride _)] at hu
  exact hu

#print axioms point
#print axioms lift_profile
#print axioms moment

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end


/-! Rates -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem alpha_second : ((2:ℝ)^(7524/10^6:ℝ))^16 * 740828973 ≤ 3*268435456 := by
  have hA : (2:ℝ)^(6/125:ℝ) ≤ 1033830736248/10^12 := by
    apply root_upper 6 125 (by decide) (by positivity) (by norm_num)
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : (2:ℕ)^6 * (10^12)^125 ≤ 1033830736248^125)
  have hB : (2:ℝ)^((7524/10^6:ℝ)*16) ≤ 1087024155632/10^12 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : (125:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num),
        show (7524/10^6:ℝ)*16*(125:ℕ)=(15:ℕ)+(6/125:ℝ) by norm_num,
        Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_natCast]
    refine (mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (2:ℝ)^15)).trans ?_
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (2:ℕ)^15 * 1033830736248 * (10^12)^125 ≤
                          1087024155632^125 * 10^12)
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  simp only [Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right hB (by norm_num : (0:ℝ) ≤ 740828973)).trans ?_
  norm_num

theorem alpha_third : (2:ℝ)^(977/10^5:ℝ) ≤ 270259484/268435456 := by
  have hA : (2:ℝ)^(977/1000:ℝ) ≤ 1968368044068/10^12 := by
    apply root_upper 977 1000 (by decide) (by positivity) (by norm_num)
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel :
      (2:ℕ)^977 * (10^12)^1000 ≤ 1968368044068^1000)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : (100:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num),
        show (977/10^5:ℝ)*(100:ℕ)=(977/1000:ℝ) by norm_num]
  refine hA.trans ?_
  norm_num

theorem primaryRate : Rate primary (19/20) (646756/10^8) := by
  refine ⟨by norm_num,by decide,?_,?_,?_,?_⟩
  · have h := rpow_lower 19 20 1 4 71925499 R (by decide) (by decide) (by decide) (by decide +kernel)
    rw [Nat.cast_one] at h
    exact h
  · exact rpow_lower 19 20 3 2 394572283 R (by decide) (by decide) (by decide) (by decide +kernel)
  · exact rpow_lower 19 20 3 4 204243422 R (by decide) (by decide) (by decide) (by decide +kernel)
  · change ((2:ℝ)^(646756/10^8:ℝ) * R/R)^16 * (749566597:ℕ) ≤ 3*R
    rw [mul_div_cancel_right₀ _ Rpos.ne']
    exact alpha_primary

theorem secondRate : Rate second (189/200) (7524/10^6) := by
  refine ⟨by norm_num,by decide,?_,?_,?_,?_⟩
  · have h := rpow_lower 189 200 1 4 72425780 R (by decide) (by decide) (by decide) (by decide +kernel)
    rw [Nat.cast_one] at h
    exact h
  · exact rpow_lower 189 200 3 2 393773166 R (by decide) (by decide) (by decide) (by decide +kernel)
  · exact rpow_lower 189 200 3 4 204537419 R (by decide) (by decide) (by decide) (by decide +kernel)
  · change ((2:ℝ)^(7524/10^6:ℝ) * R/R)^16 * (740828973:ℕ) ≤ 3*R
    rw [mul_div_cancel_right₀ _ Rpos.ne']
    exact alpha_second

theorem thirdRate : Rate third (469/500) (977/10^5) := by
  refine ⟨by norm_num,by decide,?_,?_,?_,?_⟩
  · have h := rpow_lower 469 500 1 4 73132026 R (by decide) (by decide) (by decide) (by decide +kernel)
    rw [Nat.cast_one] at h
    exact h
  · exact rpow_lower 469 500 3 2 392657122 R (by decide) (by decide) (by decide) (by decide +kernel)
  · exact rpow_lower 469 500 3 4 204949726 R (by decide) (by decide) (by decide) (by decide +kernel)
  · have hu : (2:ℝ)^(977/10^5:ℝ)*R / third.L ≤ 1 := by
      rw [div_le_iff₀ (by norm_num [third]),one_mul]
      exact (le_div_iff₀ (by norm_num : (0:ℝ) < 268435456)).mp alpha_third
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) hu 16) (Nat.cast_nonneg (α:=ℝ) third.peak)).trans ?_
    norm_num [third,R]

#print axioms primaryRate
#print axioms secondRate
#print axioms thirdRate

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end



/-! Gate -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

open Finset
variable {c : Config} {T : ℕ → ℕ} {s α : ℝ}

theorem profile_pos (ha : Rate c s α) (hc : Checked c T) {x : ℕ} (hx : x%3 ≠ 0) :
    0 < profile c s T x := by
  have hh := (child_bound hc ha (first x)).1
  have hp : 0 < (c.vmax:ℝ) := by exact_mod_cast hc.maxpos
  unfold profile
  rw [(representation hx).2.2]
  exact div_pos (mul_pos (by positivity) hh) hp

theorem profile_upper (ha : Rate c s α) (hc : Checked c T) (x : ℕ) :
    profile c s T x ≤ 1 := by
  have hp : 0 < (c.vmax:ℝ) := by exact_mod_cast hc.maxpos
  rw [profile,div_le_iff₀ hp,one_mul]
  by_cases hz : x%3 = 0
  · have h1 : x%3 ≠ 1 := by omega
    have h2 : x%3 ≠ 2 := by omega
    simp [v,h1,h2]
  obtain ⟨h1,h2,h3⟩ := representation (c:=c) (T:=T) (s:=s) hz
  rw [h3]
  have hm : (2:ℝ)^(-((gapIndex x):ℝ)*s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ha.nonneg)
  exact (mul_le_of_le_one_left (child_nn _ _ _ _) hm).trans (child_bound hc ha _).2

theorem gate (hc : Checked primary T) :
    Prune.OneLift (profile primary (19/20) T) := by
  have hn (x : ℕ) : 0 ≤ profile primary (19/20) T x :=
    div_nonneg (v_nn _ _ _ _) (Nat.cast_nonneg _)
  refine ⟨hn, profile_upper primaryRate hc, ?_, ?_, ?_⟩
  · intro x hx
    simp [profile,v,hx]
  · intro x hx
    have hp : 0 < (primary.vmax:ℝ) := by exact_mod_cast hc.maxpos
    rw [profile,v, ite_eq_left hx,div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (child_bound hc primaryRate _).2 (by positivity)
  · intro x hx
    have h := moment primaryRate hc hx
    have h0 := single_le_sum
      (f:=fun j => ((2:ℝ)^(646756/10^8:ℝ) * profile primary (19/20) T x /
          transfer (19/20) (profile primary (19/20) T) (x + 3*primary.n*j))^16)
      (fun j _ => by positivity) (show 0 ∈ range 3 by decide)
    have ht := h0.trans h
    rw [Nat.mul_zero, Nat.add_zero] at ht
    exact Prune.single (hn x) (point hc primaryRate hx).1 (by norm_num) ht

#print axioms profile_pos
#print axioms profile_upper
#print axioms gate

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end


/-! Stats -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

open Finset
variable {c d : Config} {T U : ℕ → ℕ} {s t α : ℝ}

theorem shift_sum (f : ℕ → ℝ) (m n : ℕ) (hf : ∀ i, f (i+n) = f i) :
    (∑ i ∈ range n, f (i+m)) = ∑ i ∈ range n, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he := sum_range_succ' (fun i => f (i+m)) n
    rw [sum_range_succ] at he
    simp only [Nat.zero_add, show n+m=m+n by omega,hf,
      show ∀ i, i+1+m = i+(m+1) by intro i;omega] at he
    exact (add_right_cancel he).symm.trans ih

theorem double_sum (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (2*k), f i) =
       (∑ i ∈ range k, f (2*i)) + ∑ i ∈ range k, f (2*i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2*i)), sum_range_succ (fun i => f (2*i+1))]
    ring

theorem odd_grid (f : ℕ → ℝ) (n : ℕ) (ho : n%2=1) (hf : ∀ i, f (i+n)=f i) :
    (∑ i ∈ range n, f (2*i)) = (∑ i ∈ range n, f i) ∧
    (∑ i ∈ range n, f (2*i+1)) = (∑ i ∈ range n, f i) := by
  have hp (i : ℕ) : f (2*(i+n)) = f (2*i) := by
    rw [show 2*(i+n)=2*i+n+n by omega,hf,hf]
  have hshift := shift_sum (fun i => f (2*i)) (n/2+1) n hp
  simp only [show ∀ i, 2*(i+(n/2+1))=2*i+1+n by intro i;omega,hf] at hshift
  have hd := double_sum f n
  rw [show 2*n=n+n by omega,sum_range_add] at hd
  simp only [show ∀ i, n+i=i+n by intro i;omega, hf] at hd
  constructor <;> linarith only [hd,hshift]

theorem triple_sum (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (3*k), f i) = ∑ i ∈ range k, (f (3*i) + f (3*i+1) + f (3*i+2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

def HasTotal (c : Config) (T : ℕ → ℕ) : Prop :=
  c.total ≤ ∑ z ∈ range c.n, if z%3=0 then 0 else T z

theorem weighted_total (hc : Checked c T) (ho : c.n%2=1) (ht : HasTotal c T) (s : ℝ) :
    (c.total:ℝ) * (1+(2:ℝ)^(-s)) ≤
         (∑ x ∈ range (3*c.n), profile c s T x) * c.vmax := by
  have hp (i : ℕ) : child c s T (i+c.n)=child c s T i := by
    simpa using (lift_child (s:=s) hc i 1).1
  have he (i : ℕ) : child c s T (2*(i+c.n)+1)=child c s T (2*i+1) := by
    rw [show 2*(i+c.n)+1=2*i+1+c.n+c.n by omega,hp,hp]
  have h2 := (odd_grid (child c s T) c.n ho hp).2
  have h4 := (odd_grid (fun i => child c s T (2*i+1)) c.n ho he).1
  simp only [show ∀ i : ℕ, 2*(2*i)=4*i by intro i;omega,h2] at h4
  have hv : 0 < (c.vmax:ℝ) := by exact_mod_cast hc.maxpos
  have ht' : (c.total:ℝ) ≤ ∑ i ∈ range c.n, child c s T i := by
    calc
      _ ≤ ((∑ i ∈ range c.n, if i%3=0 then 0 else T i : ℕ):ℝ) := by exact_mod_cast ht
      _ ≤ _ := by
        rw [Nat.cast_sum]
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        unfold child raw
        split
        · simp
          positivity
        · rw [Nat.mod_eq_of_lt hi']
  refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 1+(2:ℝ)^(-s))).trans_eq ?_
  rw [triple_sum]
  conv_rhs => rw [sum_mul]
  have hv' (i : ℕ) : (profile c s T (3*i) + profile c s T (3*i+1) + profile c s T (3*i+2)) * c.vmax =
      (2:ℝ)^(-s) * child c s T (4*i+1) + child c s T (2*i+1) := by
    unfold profile v
    rw [add_mul, add_mul, div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne']
    simp only [show (3*i)%3=0 by omega, show (3*i+1)%3=1 by omega, show (3*i+2)%3=2 by omega,
      show (3*i+1)/3=i by omega, show (3*i+2)/3=i by omega]
    norm_num
  simp only [hv']
  rw [sum_add_distrib,← mul_sum,h2,h4]
  ring

theorem total_primary (hc : Checked primary T) (ht : HasTotal primary T) :
    (4727783172326704:ℝ)*(1 + (2:ℝ)^(1/20:ℝ)/2) ≤
      (∑ x ∈ range (3^21),profile primary (19/20) T x)*1140162560 := by
  have h := weighted_total hc (by decide) ht (19/20)
  rw [show -(19/20:ℝ) = 1/20-1 by norm_num,
    Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one] at h
  exact h

#print axioms odd_grid
#print axioms weighted_total
#print axioms total_primary

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end

/-! Compare -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

variable {c d : Config} {T U : ℕ → ℕ} {s t α : ℝ}

def Quotients (c d : Config) (T U : ℕ → ℕ) (u w : ℕ) : Prop :=
  ∀ i < c.n, i%3 ≠ 0 → raw c T i * w ≤ raw d U i * u

theorem compare_raw (hc : Checked c T) (hn : c.n=3*d.n)
    {u w : ℕ} (hw : Quotients c d T U u w)
    {z : ℕ} (hz : z%3 ≠ 0) : raw c T z * w ≤ raw d U z * u := by
  have he := hw (z%c.n) (Nat.mod_lt _ hc.npos) (hc.mod_row hz)
  simpa only [raw,Nat.mod_mod,Nat.mod_mod_of_dvd z (show d.n ∣ c.n by
    exact ⟨3,by rw [hn, Nat.mul_comm]⟩)] using he

theorem compare (hc : Checked c T) (hd : Checked d U) (hn : c.n=3*d.n)
    {u w : ℕ} (hw : Quotients c d T U u w) (hp : 0<w)
    (hst : t ≤ s) (he : (u:ℝ)*d.vmax ≤ (2:ℝ)^α * (w*c.vmax)) (x : ℕ) :
    profile c s T x ≤ (2:ℝ)^α * profile d t U x := by
  let C := (u:ℝ)/w
  have h0 : 0 < (w:ℝ) := by exact_mod_cast hp
  have hc' : 0 < (c.vmax:ℝ) := by exact_mod_cast hc.maxpos
  have hd' : 0 < (d.vmax:ℝ) := by exact_mod_cast hd.maxpos
  have r (z : ℕ) (hz : z%3 ≠ 0) :
      (raw c T z:ℝ) ≤ C * raw d U z := by
    unfold C
    rw [div_mul_eq_mul_div,le_div_iff₀ h0,mul_comm (u:ℝ)]
    exact_mod_cast compare_raw hc hn hw hz
  have hch (z : ℕ) : child c s T z ≤ C * child d t U z := by
    unfold child
    split
    · rename_i hz
      rw [mul_left_comm C]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hst)
         (r _ (by omega)) (by positivity) (by positivity)
    · exact r z (by assumption)
  have hv : v c s T x ≤ C * v d t U x := by
    unfold v
    split
    · rw [mul_left_comm C]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (neg_le_neg hst)) (hch _) (child_nn _ _ _ _) (by positivity)
    · split
      · exact hch _
      · simp
  have hk : C * (d.vmax:ℝ) ≤ (2:ℝ)^α * c.vmax := by
    unfold C
    rw [div_mul_eq_mul_div,div_le_iff₀ h0]
    rw [mul_assoc, mul_comm (c.vmax:ℝ)]
    exact he
  unfold profile
  rw [← mul_div_assoc,div_le_div_iff₀ hc' hd']
  refine (mul_le_mul_of_nonneg_right hv hd'.le).trans ?_
  rw [mul_right_comm C, mul_right_comm ((2:ℝ)^α)]
  exact mul_le_mul_of_nonneg_right hk (v_nn _ _ _ _)

theorem switch₁ (h : Checked primary T) (g : Checked second U)
    (hq : Quotients primary second T U 1079508992 1080131584) (x : ℕ) :
    profile primary (19/20) T x ≤
       (2:ℝ)^(420/1000:ℝ) * profile second (189/200) U x := by
  refine compare h g (by decide) hq (by decide) (by norm_num) ?_ x
  norm_num [primary,second]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (50:ℕ)≠0)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  norm_num

theorem switch₂ (h : Checked second T) (g : Checked third U)
    (hq : Quotients second third T U 1445560320 3053728629) (x : ℕ) :
    profile second (189/200) T x ≤
       (2:ℝ)^(415/1000:ℝ) * profile third (469/500) U x := by
  refine compare h g (by decide) hq (by decide) (by norm_num) ?_ x
  norm_num [second,third]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (200:ℕ)≠0)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  norm_num

#print axioms compare
#print axioms switch₁
#print axioms switch₂

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end
