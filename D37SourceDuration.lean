module
public import D37SourcePhysical
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The short-age cost for actual integer sites. A finite 12-trit
upper-pressure comparison suffices, including its entire geometric tail. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Duration
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def a : ℝ := 250/467
def p : ℝ := 69/100
def K : ℝ := 7522/10000
def correction : ℝ := 1+1/(3:ℝ)^23
def Q : ℕ := 3^12

theorem a_pos : 0 < a := by norm_num [a]
theorem a_le : a ≤ 0.53534 := by norm_num [a]
theorem p_pos : 0 < p := by norm_num [p]

theorem digit_price : e (-a) ≤ p := by
  have h : 100/69 ≤ e a := by
    unfold e
    apply power_bottom 250 467 <;> norm_num [a]
  rw [e_neg,inv_le_iff_one_le_mul₀ (e_pos _),p]
  linarith only [h]

theorem duration_price : (3:ℝ)^a * correction * K ≤ e 0.437705 := by
  have h₃ : (3:ℝ) ≤ e 1.585 := by
    unfold e
    apply power_bottom 317 200 <;> norm_num
  have h₁ : (3:ℝ)^a ≤ e (1.585*a) := by
    refine (Real.rpow_le_rpow (by norm_num) h₃ a_pos.le).trans_eq ?_
    exact (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
  have h₂ : correction * K ≤ e (-(76/185)) := by
    have h : e (76/185) ≤ 10^7/7522001 := by
      unfold e
      apply power_top 76 185 <;> norm_num
    rw [e_neg,← one_div,le_div_iff₀ (e_pos _)]
    unfold correction K
    linarith only [h]
  rw [mul_assoc]
  refine (mul_le_mul h₁ h₂ (by norm_num [correction,K]) (e_pos _).le).trans ?_
  rw [← e_add]
  exact e_mono (by norm_num [a])

def ray : ℕ → ℕ → ℕ
  | x,0 => x
  | x,j+1 => 4*ray x j+1

def head (x : ℕ) := if x%3=1 then (2:ℕ) else 1
def initial (x : ℕ) := (2^(head x)*x-1)/3
def gap (y : ℕ) := padicValNat 2 (3*y+1)

theorem ray_shift (x n : ℕ) : ray x (n+1) = ray (4*x+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ray,ih]
    rfl

theorem gap_pos {y : ℕ} (hy : Odd y) : 0 < gap y := by
  have h := two_pow_mul_collatzAccel y
  have ho := Nat.odd_iff.mp (odd_collatzAccel y)
  have hu := Nat.odd_iff.mp hy
  by_contra! h0
  have hh : padicValNat 2 (3*y+1) = 0 := Nat.eq_zero_of_le_zero h0
  rw [hh,pow_zero,one_mul] at h
  omega

theorem digit_odd (x n : ℕ) : (2^(2*n+1)*x)%3 = (2*x)%3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add,
      show 2^(2*n+1)*2^2*x=4*(2^(2*n+1)*x) by ring]
    omega

theorem digit_even (x n : ℕ) : (2^(2*n+2)*x)%3 = x%3 := by
  induction n with
  | zero => norm_num;omega
  | succ n ih =>
    rw [show 2*(n+1)+2 = 2*n+2+2 by omega,pow_add,
      show 2^(2*n+2)*2^2*x=4*(2^(2*n+2)*x) by ring]
    omega

theorem solve {x y : ℕ} (hy : Odd y) (hx : collatzAccel y = x) :
    ∃ j : ℕ, gap y = head x+2*j ∧ y = ray (initial x) j := by
  have h : 2^(gap y)*x = 3*y+1 := by rw [← hx];exact two_pow_mul_collatzAccel y
  have hg := gap_pos hy
  obtain ⟨j,hj⟩ : ∃ j, gap y = 2*j+1 ∨ gap y = 2*j+2 := by
    exact ⟨(gap y-1)/2,by omega⟩
  have hr : gap y = head x+2*j ∧ 3*initial x+1 = 2^(head x)*x := by
    rcases hj with hj|hj
    · rw [hj] at h
      have ht := digit_odd x j
      rw [h] at ht
      have hu : x%3 ≠ 1 := by omega
      unfold initial head
      rw [ite_eq_right hu]
      norm_num
      omega
    · rw [hj] at h
      have ht := digit_even x j
      rw [h] at ht
      have hu : x%3 = 1 := by omega
      unfold initial head
      rw [ite_eq_left hu]
      norm_num
      omega
  refine ⟨j,hr.1,?_⟩
  have hv (i : ℕ) : 3*ray (initial x) i+1=2^(head x+2*i)*x := by
    induction i with
    | zero => simpa only [ray,mul_zero,add_zero] using hr.2
    | succ i ih =>
      rw [ray,show head x+2*(i+1) = head x+2*i+2 by omega,pow_add]
      calc
        _ = 4*(3*ray (initial x) i+1) := by ring
        _ = _ := by rw [ih];ring
  rw [hr.1,← hv] at h
  omega

def cost (V : ℕ → ℝ) (x : ℕ) : ℕ → ℝ
  | 0 => 12/(1-p^2)
  | n+1 => V x + p^2 * cost V (4*x+1) n

structure Profile where
  V : ℕ → ℝ
  periodic : ∀ y, V (y+Q)=V y
  bound : ∀ y, 0 ≤ V y ∧ V y ≤ 12
  floor : ∀ y, y%3 ≠ 0 → 1 ≤ V y
  rows : ∀ x < 3*Q, 0 < x → x%3 ≠ 0 →
    p^(head x)*cost V (initial x) 32 ≤ K*V x

theorem Profile.period (w : Profile) (x n : ℕ) : w.V (x+n*Q) = w.V x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,← add_assoc,w.periodic,ih]

theorem shift_affine (x n q : ℕ) : 4*(x+n*q)+1 = 4*x+1+(4*n)*q := by
  rw [mul_add,← mul_assoc 4 n q]
  omega

theorem cost_shift (V : ℕ → ℝ) (q : ℕ) (h : ∀ x n, V (x+n*q) = V x)
    (j x n : ℕ) : cost V (x+n*q) j = cost V x j := by
  induction j generalizing x n with
  | zero => simp only [cost]
  | succ j ih =>
    simp only [cost]
    rw [h x n]
    exact congrArg (fun z => V x+p^2*z)
      ((congrArg (fun z => cost V z j) (shift_affine x n q)).trans (ih (4*x+1) (4*n)))

theorem Profile.cost_period (w : Profile) (j x n : ℕ) :
    cost w.V (x+n*Q) j = cost w.V x j := cost_shift w.V Q w.period j x n

theorem Profile.recur (w : Profile) {x : ℕ} (hu : x%3 ≠ 0) :
    p^(head x)*cost w.V (initial x) 32 ≤ K*w.V x := by
  let m := x%(3*Q)
  let n := x/(3*Q)
  have hm : m < 3*Q := Nat.mod_lt _ (by decide)
  have he : x = m+3*n*Q := by
    rw [show 3*n*Q=3*Q*n by ring]
    exact (Nat.mod_add_div x (3*Q)).symm
  have hr : x%3=m%3 := by unfold Q at he;omega
  have hm' : m%3 ≠ 0 := hr ▸ hu
  have hp : 0 < m := by omega
  have h₁ : head x=head m := by unfold head;rw [hr]
  have h₂ : initial x = initial m+(2^head m*n)*Q := by
    unfold initial
    rw [h₁]
    have h : 2^head m*x = 2^head m*m + 3*((2^head m*n)*Q) := by
      rw [he]
      ring
    have hm₁ : 0 < 2^head m*m := by positivity
    rw [h]
    omega
  have h₃ : w.V x=w.V m := by rw [he,w.period]
  rw [h₁,h₂,h₃,w.cost_period]
  exact w.rows m hm hp hm'

theorem Profile.decreasing (w : Profile) (x n : ℕ) :
    cost w.V x (n+1) ≤ cost w.V x n := by
  induction n generalizing x with
  | zero =>
    simp only [cost]
    have h := (w.bound x).2
    unfold p
    linarith only [h]
  | succ n ih =>
    rw [cost,cost]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (sq_nonneg _))

theorem Profile.positive (w : Profile) (x n : ℕ) : 0 ≤ cost w.V x n := by
  induction n generalizing x with
  | zero => norm_num [cost,p]
  | succ n ih =>
    rw [cost]
    exact add_nonneg (w.bound _).1 (mul_nonneg (sq_nonneg _) (ih _))

theorem Profile.ray_bound (w : Profile) (x n : ℕ) :
    ∑ j ∈ range n, (p^2)^j*w.V (ray x j) ≤ cost w.V x 32 := by
  induction n generalizing x with
  | zero => rw [sum_range_zero];exact w.positive _ _
  | succ n ih =>
    rw [sum_range_succ',ray,pow_zero,one_mul,add_comm]
    refine le_trans ?_ (w.decreasing x 32)
    rw [cost]
    refine add_le_add le_rfl (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (ih (4*x+1)) (sq_nonneg _)))
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [ray_shift,pow_succ];ring

#print axioms duration_price
#print axioms solve
#print axioms Profile.recur
#print axioms Profile.ray_bound

theorem Profile.row_sum (w : Profile) {x : ℕ} (hx : x%3 ≠ 0) (S : Finset ℕ)
    (hs : ∀ y ∈ S, Odd y ∧ collatzAccel y = x) :
    ∑ y ∈ S, p^(gap y)*w.V y ≤ K*w.V x := by
  let j := fun y : ℕ => (gap y-head x)/2
  let A := fun i : ℕ => (p^2)^i*w.V (ray (initial x) i)
  have h (y : ℕ) (hy : y ∈ S) :
      gap y=head x+2*j y ∧ y=ray (initial x) (j y) := by
    obtain ⟨l,hl,h₁⟩ := solve (hs y hy).1 (hs y hy).2
    rw [show j y=l by unfold j;omega]
    exact ⟨hl,h₁⟩
  have hj : Set.InjOn j S := by
    intro y hy z hz h'
    exact (h y hy).2.trans (by rw [h'];exact (h z hz).2.symm)
  have hu : S.image j ⊆ range (S.sup j + 1) := by
    intro k hk
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hy))
  refine le_trans ?_ (w.recur hx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w.ray_bound _ (S.sup j+1))
    (pow_nonneg p_pos.le _))
  calc
    _ = p^(head x)*∑ i ∈ S.image j, A i := by
      rw [sum_image hj,mul_sum]
      refine sum_congr rfl ?_
      intro y hy
      unfold A
      rw [(h y hy).1,pow_add,pow_mul, (h y hy).2.symm,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hu
      (fun _ _ _ => mul_nonneg (pow_nonneg (sq_nonneg _) _) (w.bound _).1))
      (pow_nonneg p_pos.le _)

theorem edge {x y n : ℕ} (hx : 0 < x) (hy : 3^22 ≤ y) (he : 2^n*x = 3*y+1) :
    (y:ℝ)^(-a) ≤ (x:ℝ)^(-a)*3^a*correction*p^n := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hy' : (3:ℝ)^22 ≤ y := by exact_mod_cast hy
  have hy₀ : 0 < (y:ℝ) := lt_of_lt_of_le (by positivity) hy'
  have h₁ : (y:ℝ)⁻¹ = (3/(2:ℝ)^n)*(x:ℝ)⁻¹*(1+1/(3*y)) := by
    have h : (2:ℝ)^n*x=3*y+1 := by exact_mod_cast he
    field_simp
    linarith only [h]
  have h₂ : (3/(2:ℝ)^n)^a = (3:ℝ)^a*(e (-a))^n := by
    rw [Real.div_rpow (by norm_num) (by positivity),e_neg,inv_pow,div_eq_mul_inv,
       ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (n:ℝ),
       Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    rfl
  have h₃ : (1+1/(3*(y:ℝ)))^a ≤ correction := by
    have h : (1:ℝ) ≤ 1+1/(3*(y:ℝ)) := le_add_of_nonneg_right (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le h (show a ≤ 1 by norm_num [a])).trans ?_
    rw [Real.rpow_one,correction]
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
      (by linarith only [hy']))
  rw [Real.rpow_neg_eq_inv_rpow,h₁,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_neg_eq_inv_rpow,h₂]
  refine le_trans ?_ (le_of_eq (show (3:ℝ)^a*p^n*(x:ℝ)^(-a)*correction =
    (x:ℝ)^(-a)*3^a*correction*p^n by ring))
  have h₄ := p_pos
  have h₅ := e_pos (-a)
  gcongr
  exact digit_price

def Profile.weight (w : Profile) (x : ℕ) := (x:ℝ)^(-a)*w.V x

theorem Profile.one_step (w : Profile) {x : ℕ} (hx : x%3 ≠ 0) (S : Finset ℕ)
    (hs : ∀ y ∈ S, Odd y ∧ 3^22 ≤ y ∧ collatzAccel y = x) :
    ∑ y ∈ S, w.weight y ≤ e 0.437705 * w.weight x := by
  have hp : 0 < x := Nat.pos_of_ne_zero (by rintro rfl;exact hx rfl)
  have hQ : 0 < correction := by norm_num [correction]
  let k := (x:ℝ)^(-a)*3^a*correction
  have hk : 0 ≤ k := by unfold k;positivity
  calc
    _ ≤ k * ∑ y ∈ S, p^(gap y)*w.V y := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro y hy
      obtain ⟨_,hl,he⟩ := hs y hy
      have h₁ : 2^(gap y)*x=3*y+1 := by rw [← he];exact two_pow_mul_collatzAccel y
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (edge hp hl h₁) (w.bound _).1
    _ ≤ k*(K*w.V x) :=
      mul_le_mul_of_nonneg_left (w.row_sum hx S (fun y hy =>
        ⟨(hs _ hy).1,(hs _ hy).2.2⟩)) hk
    _ = (3:ℝ)^a*correction*K*w.weight x := by unfold k weight;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right duration_price
       (mul_nonneg (by positivity) (w.bound _).1)

#print axioms Profile.row_sum
#print axioms edge
#print axioms Profile.one_step

theorem ancestor_unit (y : ℕ) : collatzAccel y % 3 ≠ 0 := by
  intro h
  have h₁ := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h)
    (2^padicValNat 2 (3*y+1))
  rw [two_pow_mul_collatzAccel] at h₁
  omega

theorem Profile.weight_nn (w : Profile) (x : ℕ) : 0 ≤ w.weight x :=
  mul_nonneg (by positivity) (w.bound x).1

theorem Profile.propagate (w : Profile) {S : Finset ℕ}
    (hs : ∀ y ∈ S, Odd y ∧ 3^22 ≤ y) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ S, w.weight y*f (collatzAccel y) ≤
      e 0.437705 * ∑ x ∈ S.image collatzAccel, w.weight x*f x := by
  rw [← sum_fiberwise_of_maps_to (t:=S.image collatzAccel) (g:=collatzAccel)
    (s:=S) (fun _ hy => mem_image_of_mem _ hy),mul_sum]
  apply sum_le_sum
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_image.mp hx
  let A := S.filter fun y => collatzAccel y = collatzAccel z
  have h : (∑ y ∈ A, w.weight y) ≤ e 0.437705*w.weight (collatzAccel z) :=
    w.one_step (ancestor_unit z) A (by
      intro y hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      exact ⟨(hs y h₁).1,(hs y h₁).2,h₂⟩)
  rw [← mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (hf _))
  rw [sum_mul]
  refine sum_congr rfl ?_
  intro y hy
  rw [(mem_filter.mp hy).2]

theorem Profile.tree (w : Profile) (n : ℕ) (S A : Finset ℕ)
    (hs : ∀ y ∈ S, Odd y ∧ (∀ j < n, 3^22 ≤ collatzAccel^[j] y) ∧
      collatzAccel^[n] y ∈ A)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ y ∈ S, w.weight y*f (collatzAccel^[n] y) ≤
      e (0.437705*n) * ∑ x ∈ A, w.weight x*f x := by
  induction n generalizing S with
  | zero =>
    simp only [Function.iterate_zero_apply,Nat.cast_zero,mul_zero,e,Real.rpow_zero,one_mul]
    exact sum_le_sum_of_subset_of_nonneg (fun y hy => (hs y hy).2.2)
      (fun _ _ _ => mul_nonneg (w.weight_nn _) (hf _))
  | succ n ih =>
    have h₁ : ∀ y ∈ S, Odd y ∧ 3^22 ≤ y := fun y hy =>
      ⟨(hs y hy).1,(hs y hy).2.1 0 (Nat.zero_lt_succ _)⟩
    have h₂ : ∀ x ∈ S.image collatzAccel, Odd x ∧
        (∀ j < n, 3^22 ≤ collatzAccel^[j] x) ∧ collatzAccel^[n] x ∈ A := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨-,h₃,h₄⟩ := hs _ hy
      exact ⟨odd_collatzAccel y,fun j hj => h₃ (j+1) (Nat.succ_lt_succ hj),h₄⟩
    rw [Nat.cast_add,Nat.cast_one,
      show 0.437705*((n:ℝ)+1)=0.437705+0.437705*n by ring,e_add,mul_assoc]
    exact (w.propagate h₁ (fun x => f (collatzAccel^[n] x)) (fun _ => hf _)).trans
      (mul_le_mul_of_nonneg_left (ih (S.image collatzAccel) h₂) (e_pos _).le)

theorem Profile.shell (w : Profile) {r L : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.1)
    (hL : 0 ≤ L) (A : Finset ℕ) (ha : ∀ x ∈ A, 0 < x ∧ (x:ℝ) ≤ e L) :
    ∑ x ∈ A, w.weight x*(x:ℝ)^(-r) ≤ 48 * e ((0.465-r)*L) := by
  let d := 1-a-r
  have hp : 1/4 ≤ d := by unfold d a;linarith only [hr']
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hp
  have hu : d ≤ 1 := by unfold d;linarith only [hr,a_pos]
  have h₁ : (e L)^d ≤ e ((0.465-r)*L) := by
    rw [e,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    apply e_mono
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by unfold d a;linarith) hL
  calc
    _ ≤ 12 * ∑ x ∈ A, (x:ℝ)^d / x := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro x hx
      have h : 0 < (x:ℝ) := by exact_mod_cast (ha x hx).1
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        (w.bound x).2 (show 0 ≤ (x:ℝ)^d/x by positivity))
      rw [weight,← Real.rpow_sub_one h.ne',
        show d-1= -a+ -r by unfold d;ring,Real.rpow_add h]
      ring
    _ ≤ 12*((e L)^d/d) := mul_le_mul_of_nonneg_left
      (shell_sum hd hu (e_pos _).le ha) (by norm_num)
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_iff₀ hd]
      have h₂ := mul_le_mul_of_nonneg_right hp (e_pos ((0.465-r)*L)).le
      linarith only [h₁,h₂]

theorem Profile.endpoint (w : Profile) {t c : ℝ} (ht : 0 ≤ t) (hc : c ≤ 0.072)
    {y : ℕ} (hy : e t ≤ y) (hu : y%3 ≠ 0) :
    (y:ℝ)^(-(1-c)) ≤ e ((0.53534-(1-c))*t)*w.weight y := by
  have hp := (e_pos t).trans_le hy
  have h : (y:ℝ)^(a-(1-c)) ≤ e ((0.53534-(1-c))*t) := by
    refine (Real.rpow_le_rpow_of_nonpos (e_pos _) hy
      (show a-(1-c) ≤ 0 by linarith only [hc,a_le])).trans ?_
    unfold e
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply e_mono
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (sub_le_sub a_le le_rfl) ht
  have hl : (y:ℝ)^(-a) ≤ w.weight y :=
    le_mul_of_one_le_right (by positivity) (w.floor _ hu)
  refine le_trans (le_of_eq ?_) (mul_le_mul h hl (by positivity) (e_pos _).le)
  rw [← Real.rpow_add hp, show a-(1-c)+ -a= -(1-c) by ring]

#print axioms Profile.propagate
#print axioms Profile.tree
#print axioms Profile.shell
#print axioms Profile.endpoint

/-- A set of physical terminals whose intermediate sites remain above
the lowest possible threshold. The root can be smaller. -/
structure History (t L : ℝ) (n : ℕ) (S : Finset ℕ) : Prop where
  odd : ∀ y ∈ S, Odd y
  unit : ∀ y ∈ S, y%3 ≠ 0
  high : ∀ y ∈ S, e t ≤ y
  floor : ∀ y ∈ S, ∀ j < n, 3^22 ≤ collatzAccel^[j] y
  root : ∀ y ∈ S, (collatzAccel^[n] y:ℝ) ≤ e L

theorem Profile.estimate (w : Profile) {t L c r : ℝ} {n : ℕ} {S : Finset ℕ}
    (H : History t L n S) (ht : 0 ≤ t) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hr' : r ≤ 0.1) (hc : c ≤ 0.072) :
    (∑ y ∈ S, (y:ℝ)^(-(1-c))*(collatzAccel^[n] y:ℝ)^(-r)) ≤
      48 * e ((0.53534-(1-c))*t+0.437705*n+(0.465-r)*L) := by
  let A := S.image (collatzAccel^[n])
  have hs : ∀ y ∈ S, Odd y ∧ (∀ j < n, 3^22 ≤ collatzAccel^[j] y) ∧
      collatzAccel^[n] y ∈ A := fun y hy =>
    ⟨H.odd y hy,H.floor y hy,mem_image_of_mem _ hy⟩
  have ha : ∀ x ∈ A, 0 < x ∧ (x:ℝ) ≤ e L := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨(odd_iter (H.odd y hy) n).pos,H.root y hy⟩
  have h₁ := w.tree n S A hs (fun x => (x:ℝ)^(-r)) (fun x => by positivity)
  have h₂ := w.shell hr hr' hL A ha
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (e_pos _).le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₃
    (e_pos ((0.53534-(1-c))*t)).le).trans_eq ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro y hy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w.endpoint ht hc (H.high y hy) (H.unit y hy))
      (by positivity)
  · rw [e_add,e_add]
    ring

theorem Profile.early (w : Profile) {t : ℝ} {n : ℕ} {S : Finset ℕ}
    (H : History t 48 n S) (ht : 0 ≤ t) :
    ∑ y ∈ S, (y:ℝ)^(-0.950:ℝ) ≤
      e (29+(0.53534-0.950)*t+0.437705*n) := by
  have h := w.estimate (c:=0.05) (r:=0) H ht (by norm_num) le_rfl (by norm_num) (by norm_num)
  rw [show (1:ℝ)-0.05=0.950 by norm_num] at h
  simp only [neg_zero,Real.rpow_zero,mul_one,sub_zero] at h
  refine h.trans ?_
  have hp : (48:ℝ) ≤ e 6 := by
    have h₀ := e_nat 6
    norm_num at h₀
    linarith only [h₀]
  refine (mul_le_mul_of_nonneg_right hp (e_pos _).le).trans ?_
  rw [← e_add]
  exact e_mono (by linarith)

theorem Profile.later (w : Profile) {u : Row} (hu : Admissible u)
    {n : ℕ} {S : Finset ℕ} (hn : (n:ℝ) < u.q*14233/u.κ)
    (H : History 14233 ((u.q*14233-u.κ*n)/u.r) n S) :
    e (-u.B-u.κ*n) * (∑ y ∈ S, (y:ℝ)^(-(1-u.c))*(collatzAccel^[n] y:ℝ)^(-u.r)) ≤
      88*e (-u.B+(0.53534-(1-u.c))*14233+(0.437705-u.κ)*n+
        (0.465-u.r)*(u.q*14233-u.κ*n)/u.r) := by
  have hL : 0 ≤ (u.q*14233-u.κ*n)/u.r := by
    have h := (lt_div_iff₀ hu.kpos).mp hn
    exact div_nonneg (sub_nonneg.mpr (by rw [mul_comm];exact h.le)) hu.rpos.le
  have hr : u.r ≤ 0.1 := by linarith only [hu.root,hu.low,hu.high]
  have h := w.estimate H (by norm_num) hL hu.rpos.le hr
    (show u.c ≤ 0.072 from hu.high)
  refine (mul_le_mul_of_nonneg_left h (e_pos _).le).trans ?_
  rw [mul_left_comm,← e_add]
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (48:ℝ) ≤ 88)
    (e_pos _).le) ?_
  exact le_of_eq (congrArg (fun t => 88*e t) (by ring))

/-- A physical short-age charge is indexed by the first-low date. -/
structure ByAge (t cutoff amount : ℝ) where
  dates : Finset ℕ
  sites : ℕ → Finset ℕ
  finite : ∀ n ∈ dates, n < 135920
  early : ∀ n ∈ dates, (n:ℝ) ≤ cutoff
  history : ∀ n ∈ dates, History t 48 n (sites n)
  paid : amount ≤ ∑ n ∈ dates, ∑ y ∈ sites n, (y:ℝ)^(-0.950:ℝ)

def ByAge.done (w : Profile) {t cutoff amount : ℝ} (b : ByAge t cutoff amount)
    (ht : 0 ≤ t) :
    Ages (44+(0.53534-0.950)*t+0.437705*cutoff) amount := by
  let M := b.dates.sup id
  have h₁ (n : ℕ) (hn : n ∈ b.dates) : n ≤ M := le_sup (f:=id) hn
  have h₂ (n : ℕ) (hn : n ∈ b.dates) : M ∈ b.dates := by
    simpa [M] using (sup_mem_of_nonempty (s:=b.dates) (f:=id) ⟨n,hn⟩)
  refine ⟨b.dates,fun n => ∑ y ∈ b.sites n, (y:ℝ)^(-0.950:ℝ),fun n => M-n,
    fun n hn => lt_of_le_of_lt (Nat.sub_le _ _) (b.finite M (h₂ n hn)),?_,?_,b.paid⟩
  · intro n hn k hk h
    have h₃ := h₁ n hn
    have h₄ := h₁ k hk
    dsimp at h
    omega
  · intro n hn
    refine (w.early (b.history _ hn) ht).trans (e_mono ?_)
    rw [Nat.cast_sub (h₁ n hn)]
    linarith only [b.early M (h₂ n hn)]

#print axioms Profile.estimate
#print axioms Profile.early
#print axioms Profile.later
#print axioms ByAge.done

/-- Integer test for the sole upper-pressure input. The supplied entries
are raw, with a common lower unit weight M. Only one period is read. -/
def read (U : ℕ → ℕ) (y : ℕ) := U (y%Q)

def upper (U : ℕ → ℕ) (M x : ℕ) : ℕ → ℕ
  | 0 => (120000*M+5238)/5239
  | n+1 => read U x + (4761*upper U M (4*x+1) n + 9999)/10000

structure IntegerRows (U : ℕ → ℕ) (M : ℕ) : Prop where
  pos : 0 < M
  bound : ∀ y < Q, U y ≤ 12*M
  unit : ∀ y < Q, y%3 ≠ 0 → M ≤ U y
  tests : ∀ x < 3*Q, 0 < x → x%3 ≠ 0 →
    10000*69^(head x)*upper U M (initial x) 32 ≤
      7522*100^(head x)*read U x

def normalized (U : ℕ → ℕ) (M x : ℕ) : ℝ := (read U x:ℝ)/M

theorem IntegerRows.cost_le {U : ℕ → ℕ} {M : ℕ} (h : IntegerRows U M) (x n : ℕ) :
    (M:ℝ)*cost (normalized U M) x n ≤ upper U M x n := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast h.pos
  induction n generalizing x with
  | zero =>
    have hn : 120000*M ≤ 5239*upper U M x 0 := by rw [upper];omega
    have ht : 120000*(M:ℝ) ≤ 5239*(upper U M x 0:ℝ) := by exact_mod_cast hn
    rw [cost,p]
    linarith only [ht]
  | succ n ih =>
    let z := upper U M (4*x+1) n
    have hh : 4761*z ≤ 10000*((4761*z+9999)/10000) := by omega
    have h₁ : 4761*(z:ℝ) ≤ 10000*(((4761*z+9999)/10000:ℕ):ℝ) := by exact_mod_cast hh
    have h₂ : (M:ℝ)*cost (normalized U M) (4*x+1) n ≤ z := ih _
    rw [cost,mul_add,normalized,mul_div_cancel₀ _ hp.ne',upper,Nat.cast_add]
    change _ ≤ (read U x:ℝ) + (((4761*z+9999)/10000:ℕ):ℝ)
    unfold p
    linarith only [h₁,h₂]

def IntegerRows.profile {U : ℕ → ℕ} {M : ℕ} (h : IntegerRows U M) : Profile := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast h.pos
  refine ⟨normalized U M,?_,?_,?_,?_⟩
  · intro y
    simp [normalized,read]
  · intro y
    unfold normalized
    refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
    exact_mod_cast h.bound _ (Nat.mod_lt y (by decide : 0 < Q))
  · intro y hy
    have hm : y%Q%3 = y%3 := Nat.mod_mod_of_dvd y (by decide : 3 ∣ Q)
    unfold normalized
    rw [le_div_iff₀ hp,one_mul]
    exact_mod_cast h.unit _ (Nat.mod_lt y (by decide : 0 < Q)) (by rw [hm];exact hy)
  · intro x hx hpos hu
    have h₁ : 10000*(69:ℝ)^(head x)*(upper U M (initial x) 32:ℝ) ≤
        7522*(100:ℝ)^(head x)*(read U x:ℝ) := by
      exact_mod_cast h.tests x hx hpos hu
    have h₂ := mul_le_mul_of_nonneg_left (h.cost_le (initial x) 32)
      (by positivity : 0 ≤ 10000*(69:ℝ)^(head x))
    have hs := h₂.trans h₁
    unfold p K
    rw [div_pow,normalized]
    field_simp
    linarith only [hs]

#print axioms IntegerRows.profile

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Duration
end
