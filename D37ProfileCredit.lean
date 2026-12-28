module

public import D37Profile
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

open Finset
namespace Credit

def r : ℕ := 1073741824
def u : ℕ := 134217728
def n : ℕ := 129140163
def p : ℝ := 116/125
def a : ℝ := 61/5000

def coef : ℕ → ℕ
  | 1 => 1564273032
  | 2 => 822160717
  | 3 => 432116536
  | 4 => 227114598
  | 5 => 119368356
  | 6 => 62738391
  | 7 => 32974448
  | 8 => 17330923
  | 9 => 9108898
  | 10 => 4787513
  | 11 => 2516252
  | 12 => 1322508
  | 13 => 695092
  | 14 => 365331
  | 15 => 192013
  | 16 => 100919
  | 17 => 53041
  | 18 => 27878
  | 19 => 14652
  | 20 => 7701
  | 21 => 4047
  | 22 => 2127
  | 23 => 1118
  | 24 => 587
  | 25 => 308
  | 26 => 162
  | 27 => 85
  | 28 => 44
  | 29 => 23
  | 30 => 12
  | _ => 0

theorem coef_lower (e : ℕ) : (coef e:ℝ)/r ≤ ((3:ℝ)/2^e)^p := by
  have hh : coef e ^ 125 * (2^e) ^ 116 ≤ r^125 * 3^116 := by
    by_cases he : e<31
    · exact (by decide +kernel : ∀ i : Fin 31, coef i ^ 125 * (2^i.val)^116 ≤ r^125*3^116) ⟨e,he⟩
    · have hz : coef e=0 := by unfold coef; split <;> omega
      simp [hz]
  have hl := rpow_lower 116 125 3 (2^e) (coef e) r (by decide) (by positivity) (by decide) hh
  norm_num only [Nat.cast_ofNat,Nat.cast_pow] at hl
  exact hl

theorem alpha : ((2:ℝ)^a)^16 * 351675838 ≤ 3*u := by
  have hb : ((2:ℝ)^a)^16 ≤ 11449 / 10000 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    apply root_upper 122 625 (by decide) (by positivity) (by norm_num [a])
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast (by decide +kernel : (2:ℕ)^122 * 10000^625 ≤ 11449^625)
  refine (mul_le_mul_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 351675838)).trans ?_
  norm_num [u]

def shift (x : ℕ) := if x%3=1 then 1 else 0
def addr (x : ℕ) := if x%3=1 then (4*(x/3)+1)%n else (2*(x/3)+1)%n
def coeff (x : ℕ) : ℝ := (2:ℝ)^(-(p * shift x))
def value (W : ℕ → ℕ → ℕ) (x j : ℕ) : ℕ :=
  if x%3=0 then 0 else W (addr x) (j+shift x)
def sc : ℝ := 5/(12*134217728)
def V (W : ℕ → ℕ → ℕ) (x j : ℕ) := sc * coeff x * value W x j
def move (x e : ℕ) := (2^e*x-1)/3
def label (j e : ℕ) := min 11 (j+e-2)
def ok (x j e : ℕ) : Bool := (2^e*x%3=1) && (2 ≤ j+e)
def summand (W : ℕ → ℕ → ℕ) (x j e : ℕ) : ℕ :=
  if ok x j e then coef (e+shift (move x e)-shift x) * value W (move x e) (label j e)
  else 0
def h (W : ℕ → ℕ → ℕ) (x j : ℕ) := (∑ i ∈ range 30, summand W x j (i+1)) / r
def L (W : ℕ → ℕ → ℕ) (x j : ℕ) : ℝ :=
  ∑ i ∈ range 30, if ok x j (i+1) then
      ((3:ℝ)/2^(i+1))^p * V W (move x (i+1)) (label j (i+1)) else 0
def cost (W : ℕ → ℕ → ℕ) (x j : ℕ) :=
  ceilDiv (value W x j ^ 16 * u) (h W x j ^ 16)

structure Rows (W : ℕ → ℕ → ℕ) : Prop where
  size : ∀ z < n, ∀ j ≤ 12, 60568 ≤ W z j ∧ W z j ≤ 131399680
  positive : ∀ x j, x < 9*n → x%3 ≠ 0 → j ≤ 11 → 0 < h W x j
  test : ∀ x j, x < 3*n → x%3 ≠ 0 → j ≤ 11 →
    (∑ l ∈ range 3, cost W (x+3*n*l) j) ≤ 351675838

theorem cancel (x y e : ℕ) (he : 1 ≤ e) :
    coeff x * ((coef (e+shift y-shift x):ℝ)/r) ≤ ((3:ℝ)/2^e)^p * coeff y := by
  refine (mul_le_mul_of_nonneg_left (coef_lower _) (by unfold coeff;positivity)).trans_eq ?_
  have hh (i : ℕ) : (2:ℝ)^(-(p*i)) = (((2:ℝ)^i)^p)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast_mul (by positivity),mul_comm p]
  have hs : shift x ≤ 1 := by unfold shift;split <;> decide
  unfold coeff
  have hb (m n : ℕ) : ((3:ℝ)/2^m)^p * (((2:ℝ)^n)^p)⁻¹ =
      ((3:ℝ)/2^(m+n))^p := by
    rw [← div_eq_mul_inv,← Real.div_rpow (by positivity) (by positivity),div_div,pow_add]
  rw [hh,hh,mul_comm,hb,hb,show e+shift y-shift x+shift x=e+shift y by omega]

variable {W : ℕ → ℕ → ℕ}

theorem index_shift (x l : ℕ) :
    addr (x+3*n*l) = addr x ∧ shift (x+3*n*l) = shift x ∧
    (x+3*n*l)%3 = x%3 := by
  have h₁ : (x+3*n*l)%3=x%3 := by rw [Nat.mul_assoc];omega
  have h₂ : (x+3*n*l)/3=x/3+n*l := by rw [Nat.mul_assoc];omega
  unfold addr shift
  rw [h₁,h₂,show 4*(x/3+n*l)+1=4*(x/3)+1+4*l*n by ring,
      show 2*(x/3+n*l)+1=2*(x/3)+1+2*l*n by ring]
  simp

theorem value_shift (x l j : ℕ) :
    value W (x+3*n*l) j = value W x j := by
  obtain ⟨ha,hb,hc⟩ := index_shift x l
  unfold value
  rw [ha,hb,hc]

theorem h_shift {x : ℕ} (j : ℕ) (hu : x%3 ≠ 0) : h W (x+9*n) j = h W x j := by
  unfold h
  refine congrArg (fun a : ℕ => a / r) ?_
  apply sum_congr rfl
  intro i _
  let e := i+1
  have hp : 0 < 2^e*x := Nat.mul_pos (by positivity) (by omega)
  have ht : 2^e*(x+9*n)=2^e*x+3*(3*n*2^e) := by ring
  have hm : move (x+9*n) e=move x e+3*n*2^e := by unfold move;rw [ht];omega
  have ho : ok (x+9*n) j e = ok x j e := by
    unfold ok
    rw [ht,show (2^e*x+3*(3*n*2^e))%3=2^e*x%3 by omega]
  have hs : shift (x+9*n) = shift x := by
    rw [show x+9*n=x+3*n*3 by ring]
    exact (index_shift x 3).2.1
  change summand W (x+9*n) j e = summand W x j e
  unfold summand
  rw [ho,hm,hs,value_shift,(index_shift _ _).2.1]

theorem cost_shift {x : ℕ} (j : ℕ) (hu : x%3 ≠ 0) :
    cost W (x+9*n) j = cost W x j := by
  unfold cost
  rw [h_shift j hu,show x+9*n=x+3*n*3 by ring,value_shift]

theorem extend_pos (f : ℕ → ℕ)
    (hp : ∀ x, x%3 ≠ 0 → f (x+9*n) = f x)
    (hb : ∀ x, x<9*n → x%3 ≠ 0 → 0 < f x)
    (x : ℕ) (hu : x%3 ≠ 0) : 0 < f x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x<9*n
    · exact hb x hx hu
    have hn : 0 < n := by decide
    have h : (x-9*n)%3 ≠ 0 := by omega
    have ht := hp _ h
    rw [show x-9*n+9*n=x by omega] at ht
    rw [ht]
    exact ih _ (by omega) h

theorem Rows.pos (hw : Rows W) (x j : ℕ) (hu : x%3 ≠ 0) (hj : j ≤ 11) : 0 < h W x j :=
  extend_pos (fun y => h W y j) (fun _ h' => h_shift j h')
    (fun z hz hu' => hw.positive z j hz hu' hj) x hu

theorem price_three (f : ℕ → ℕ) (x d : ℕ) :
    (∑ l ∈ range 3, f (x+d*l)) = f x + f (x+d) + f (x+2*d) := by
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_one,
    Nat.mul_comm d 2]

theorem extend_price (b m : ℕ) (_hn : 0 < m) (f : ℕ → ℕ)
    (hp : ∀ x, x%3 ≠ 0 → f (x+9*m) = f x)
    (hb : ∀ x, x<3*m → x%3 ≠ 0 → (∑ l ∈ range 3, f (x+3*m*l)) ≤ b)
    (x : ℕ) (hu : x%3 ≠ 0) :
    (∑ l ∈ range 3, f (x+3*m*l)) ≤ b := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hx : x<3*m
    · exact hb x hx hu
    have h : (x-3*m)%3 ≠ 0 := by omega
    have ht := ih _ (by omega) h
    have hs := hp _ h
    rw [show x-3*m+9*m=x+2*(3*m) by omega] at hs
    rw [price_three,show x-3*m+3*m=x by omega,
      show x-3*m+2*(3*m)=x+3*m by omega,Nat.add_assoc] at ht
    rw [price_three,hs,Nat.add_comm _ (f (x-3*m))]
    exact ht

theorem Rows.price (hw : Rows W) (x j : ℕ) (hu : x%3 ≠ 0) (hj : j ≤ 11) :
    (∑ l ∈ range 3, cost W (x+3*n*l) j) ≤ 351675838 :=
  extend_price 351675838 n (by decide) (fun y => cost W y j) (fun _ h => cost_shift j h)
    (fun z hz hu' => hw.test z j hz hu' hj) x hu

theorem coeff_pos (x : ℕ) : 0 < coeff x := by unfold coeff; positivity
theorem sc_pos : 0 < sc := by norm_num [sc]

theorem mul_lower {A B C D S Z : ℝ} (h₁ : A*B ≤ C*D) (h₂ : 0 ≤ S) (h₃ : 0 ≤ Z) :
    S*A*(B*Z) ≤ C*(S*D*Z) := by
  calc
    _ = A*B*(S*Z) := by ring
    _ ≤ C*D*(S*Z) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg h₂ h₃)
    _ = _ := by ring

theorem lower (W : ℕ → ℕ → ℕ) (x j : ℕ) :
    (sc * coeff x) * h W x j ≤ L W x j := by
  have hr : 0 < (r:ℝ) := by norm_num [r]
  have hf : (h W x j:ℝ) ≤ (∑ i ∈ range 30, (summand W x j (i+1):ℝ)) / r := by
    rw [le_div_iff₀ hr,← Nat.cast_sum]
    exact_mod_cast Nat.div_mul_le_self (∑ i ∈ range 30, summand W x j (i+1)) r
  refine (mul_le_mul_of_nonneg_left hf (mul_pos sc_pos (coeff_pos x)).le).trans ?_
  rw [sum_div,mul_sum,L]
  apply sum_le_sum
  intro i _
  unfold summand
  split
  · rw [Nat.cast_mul, ← div_mul_eq_mul_div]
    exact mul_lower (cancel x _ (i+1) (by omega)) sc_pos.le (Nat.cast_nonneg _)
  · simp

theorem individual (hw : Rows W) {x j : ℕ} (hu : x%3 ≠ 0) (hj : j ≤ 11) :
    0 < L W x j ∧ ((2:ℝ)^a * V W x j / L W x j)^16 * u ≤
      ((2:ℝ)^a)^16 * cost W x j := by
  have hh := hw.pos x j hu hj
  have hh' : 0 < (h W x j:ℝ) := by exact_mod_cast hh
  have hp := mul_pos sc_pos (coeff_pos x)
  have hl := mul_pos hp hh'
  have hk := lower W x j
  have hr : 0 ≤ V W x j := mul_nonneg hp.le (Nat.cast_nonneg _)
  refine ⟨hl.trans_le hk,?_⟩
  have hd : V W x j / L W x j ≤ (value W x j:ℝ) / h W x j := by
    refine (div_le_div₀ hr le_rfl hl hk).trans_eq ?_
    exact mul_div_mul_left _ _ hp.ne'
  have hv := pow_le_pow_left₀ (div_nonneg hr (hl.trans_le hk).le) hd 16
  have hm : ((value W x j:ℝ) / h W x j)^16 * u ≤ cost W x j := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact_mod_cast ceilDiv_spec (x := value W x j ^ 16 * u) (y := h W x j ^ 16) (by positivity)
  rw [mul_div_assoc,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg u)).trans hm) (by positivity)

theorem shift_self (x j l : ℕ) :
    V W (x+3*n*l) j = V W x j := by
  have h₁ : (x+3*n*l)%3=x%3 := by rw [Nat.mul_assoc];omega
  have h₂ : (x+3*n*l)/3=x/3+n*l := by rw [Nat.mul_assoc];omega
  have h₃ : addr (x+3*n*l)=addr x := by
    unfold addr
    rw [h₁,h₂,show 4*(x/3+n*l)+1=4*(x/3)+1+4*l*n by ring,
      show 2*(x/3+n*l)+1=2*(x/3)+1+2*l*n by ring]
    simp only [Nat.add_mul_mod_self_right]
  unfold V coeff value shift
  rw [h₁,h₃]

theorem moment (hw : Rows W) {x j : ℕ} (hu : x%3 ≠ 0) (hj : j ≤ 11) :
    (∑ l ∈ range 3, ((2:ℝ)^a * V W x j / L W (x+3*n*l) j)^16) ≤ 3 := by
  apply le_of_mul_le_mul_right _ (show 0 < (u:ℝ) by norm_num [u])
  rw [sum_mul]
  have ht : ∑ l ∈ range 3, (cost W (x+3*n*l) j:ℝ) ≤ 351675838 := by
    exact_mod_cast hw.price x j hu hj
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ ((2:ℝ)^a)^16)).trans alpha)
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  have hn : (x+3*n*l)%3 ≠ 0 := by rw [Nat.mul_assoc];omega
  simpa only [shift_self] using (individual hw hn hj).2

theorem cap (hw : Rows W) {x j : ℕ} (hu : x%3 ≠ 0) (hj : j ≤ 11) :
    1 ≤ 2^14 * V W x j ∧ V W x j ≤ 41 / 100 := by
  have hv := hw.size (addr x) (by unfold addr;split <;> exact Nat.mod_lt _ (by decide))
    (j+shift x) (by unfold shift;split <;> omega)
  have hb : (60568:ℝ) ≤ value W x j ∧ (value W x j:ℝ) ≤ 131399680 := by
    rw [value, ite_eq_right hu]
    exact_mod_cast hv
  have hs : (1:ℝ)/2 ≤ coeff x ∧ coeff x ≤ 1 := by
    have ha : 0 ≤ p * (shift x:ℝ) ∧ p * (shift x:ℝ) ≤ 1 := by
      unfold p shift; split <;> norm_num
    refine ⟨?_,Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr ha.1)⟩
    have hm := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg ha.2)
    unfold coeff
    simpa [Real.rpow_neg] using hm
  unfold V
  have hb' := mul_le_mul hs.1 hb.1 (by norm_num) (coeff_pos x).le
  have ht := mul_le_mul hs.2 hb.2 (Nat.cast_nonneg _) (by norm_num)
  unfold sc
  constructor <;> linarith only [hb',ht]

def Total (W : ℕ → ℕ → ℕ) : Prop :=
  (∑ i ∈ range n, ∑ j ∈ range 13, W i j) ≤ 3671286160093960

theorem sum_at (W : ℕ → ℕ → ℕ) (x : ℕ) :
    (∑ j ∈ range 12, V W x j) ≤ sc * ∑ j ∈ range 13, (W (addr x) j : ℝ) := by
  have hp : coeff x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (neg_nonpos.mpr (mul_nonneg (by norm_num [p]) (Nat.cast_nonneg _)))
  have hh : (∑ j ∈ range 12, (value W x j:ℝ)) ≤ ∑ j ∈ range 13, (W (addr x) j:ℝ) := by
    by_cases hx : x%3=0
    · simp only [value,ite_eq_left hx,Nat.cast_zero,sum_const_zero]
      exact sum_nonneg fun _ _ => Nat.cast_nonneg _
    simp only [value,ite_eq_right hx,shift]
    by_cases he : x%3=1
    · simp only [ite_eq_left he]
      rw [sum_range_succ' (fun j => (W (addr x) j:ℝ)) 12]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · simp only [ite_eq_right he,Nat.add_zero]
      rw [sum_range_succ (fun j => (W (addr x) j:ℝ)) 12]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  unfold V
  rw [← mul_sum]
  exact mul_le_mul (mul_le_of_le_one_right sc_pos.le hp) hh
    (sum_nonneg fun _ _ => Nat.cast_nonneg _) sc_pos.le

theorem total_bound (ht : Total W) :
    (∑ j ∈ range 12, ∑ x ∈ range (3*n), V W x j) ≤ (3:ℝ)*n := by
  let f (x : ℕ) := ∑ j ∈ range 13, (W (x%n) j:ℝ)
  have hv (x : ℕ) : f (x+n) = f x := by simp [f]
  have he (x : ℕ) : f (2*(x+n)+1)=f (2*x+1) := by
    rw [show 2*(x+n)+1=2*x+1+n+n by omega,hv,hv]
  have h2 := (odd_grid f n (by decide) hv).2
  have h4 := (odd_grid (fun i => f (2*i+1)) n (by decide) he).1
  simp only [show ∀ i : ℕ,2*(2*i)=4*i by intro i;omega,h2] at h4
  have hl (i : ℕ) : (∑ j ∈ range 12, V W (3*i) j) +
      (∑ j ∈ range 12, V W (3*i+1) j) + (∑ j ∈ range 12, V W (3*i+2) j) ≤
        sc * f (4*i+1) + sc * f (2*i+1) := by
    have hh := add_le_add (sum_at W (3*i+1)) (sum_at W (3*i+2))
    have h0 (j : ℕ) : V W (3*i) j = 0 := by simp [V,value]
    simp only [h0,sum_const_zero,zero_add]
    have hh1 : addr (3*i+1) = (4*i+1)%n := by
      rw [addr,ite_eq_left (show (3*i+1)%3=1 by omega),show (3*i+1)/3=i by omega]
    have hh2 : addr (3*i+2) = (2*i+1)%n := by
      rw [addr,ite_eq_right (show (3*i+2)%3≠1 by omega),show (3*i+2)/3=i by omega]
    rw [hh1,hh2] at hh
    exact hh
  have hs : (∑ i ∈ range n, f i) ≤ 3671286160093960 := by
    have hm : (∑ i ∈ range n, ∑ j ∈ range 13, (W i j:ℝ)) ≤ 3671286160093960 := by
      exact_mod_cast ht
    refine le_trans ?_ hm
    refine sum_le_sum ?_
    intro i hi
    simp [f,Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [sum_comm,triple_sum]
  refine (sum_le_sum (fun i _ => hl i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,h4,h2]
  unfold sc n
  unfold n at hs
  linarith only [hs]

theorem final_switch {T : ℕ → ℕ} (hc : Checked third T) (hw : Rows W)
    {x : ℕ} (hx : x%3 ≠ 0) :
    profile third (469/500) T x ≤ (2:ℝ)^14 * V W x 0 :=
  (profile_upper thirdRate hc x).trans (cap hw hx (by decide : 0 ≤ 11)).1

#print axioms coef_lower
#print axioms moment
#print axioms cap
#print axioms total_bound
#print axioms final_switch

end Credit

end
end CollatzLocal.Narrow.DensityRoute.Port.Profile
end
