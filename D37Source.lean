module
public import D37SourceBase
public import CollatzPosDens.Maps.Syracuse
public import CollatzPosDens.Maps.OrbitHitsSeedOnce
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! The physical source at T=14233. The residual hypotheses are defined at the end. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


namespace Bellman


/-- A lower bound by the tangent at the smaller nonnegative argument. -/
theorem tangent (n : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ((n:ℝ)+1)*x^n*(y-x) ≤ y^(n+1)-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx hxy (n+1)) (sub_nonneg.mpr hxy)
    simp only [pow_succ] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

/-- When y resets the running minimum, b is y^16 times the next potential. -/
theorem record (x y z b : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : b = y^16*z) :
    17*b*(x-min x y)+(min x y)^17*z ≤ x^17*z := by
  rcases le_total x y with h | h
  · rw [min_eq_left h];simp
  · rw [min_eq_right h, he]
    have ht := tangent 16 y x hy h
    norm_num at ht
    linarith only [mul_le_mul_of_nonneg_right ht hz]

/-- A finite conditional expectation inequality with an arbitrary
history-dependent, nonnegative multiplier. -/
theorem condition {I J : Type} (s : Finset I) (t : I → Finset J)
    (p f a : I → ℝ) (q g : I → J → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : ∀ i ∈ s, ∑ j ∈ t i, q i j*g i j ≤ a i) :
    ∑ i ∈ s, ∑ j ∈ t i, (p i * q i j)*(f i ^ 17 * g i j) ≤
    ∑ i ∈ s, p i*(f i ^ 17 * a i) := by
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (hm i hi)
    (mul_nonneg (hp _ hi) (pow_nonneg (hf _ hi) 17))
  rw [mul_sum] at h
  rw [← mul_assoc]
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro j _
  ring

/-- The running minimum uses a common clock and arbitrary joint path weights. -/
theorem average {I : Type} (s : Finset I) (p x y z t : I → ℝ) (b : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hz : ∀ i ∈ s, 0 ≤ z i) (he : ∀ i ∈ s, b=(y i)^16*z i)
    (hm : ∑ i ∈ s, p i*((x i)^17*z i) ≤ ∑ i ∈ s, p i*((x i)^17*t i)) :
    17*b*(∑ i ∈ s, p i*(x i-min (x i) (y i))) +
    ∑ i ∈ s, p i*((min (x i) (y i))^17*z i) ≤
    ∑ i ∈ s, p i*((x i)^17*t i) := by
  rw [mul_sum, ← sum_add_distrib]
  refine le_trans ?_ hm
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left
    (record (x i) (y i) (z i) b (hy _ hi) (hz _ hi) (he _ hi)) (hp _ hi)
  linarith only [h]

theorem budget (b d u : ℕ → ℝ) (n : ℕ)
    (h : ∀ j < n, 17*b j*d j + u (j+1) ≤ u j) :
    17*(∑ j ∈ range n, b j*d j) + u n ≤ u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h₁ := ih fun j hj => h j (by omega)
    have h₂ := h n (by omega)
    linarith only [h₁,h₂]

/-- Full finite-horizon record estimate. The path law can keep all
stopping times, trits and branch choices jointly. -/
theorem finite {I : Type} (s : Finset I) (p : I → ℝ)
    (b : ℕ → ℝ) (m z y : ℕ → I → ℝ) (n : ℕ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hz : ∀ j ≤ n, ∀ i ∈ s, 0 ≤ z j i)
    (hy : ∀ j < n, ∀ i ∈ s, 0 ≤ y j i)
    (he : ∀ j < n, ∀ i ∈ s, b j=(y j i)^16*z (j+1) i)
    (step : ∀ j < n, ∀ i, m (j+1) i=min (m j i) (y j i))
    (hm : ∀ j < n, ∑ i ∈ s, p i*((m j i)^17*z (j+1) i) ≤
                   ∑ i ∈ s, p i*((m j i)^17*z j i))
    (start : ∀ i ∈ s, m 0 i=1 ∧ z 0 i=1) :
    17*(∑ j ∈ range n, b j*∑ i ∈ s, p i*(m j i-m (j+1) i)) ≤ ∑ i ∈ s, p i := by
  let U := fun j => ∑ i ∈ s, p i*((m j i)^17*z j i)
  have h₀ : U 0 = ∑ i ∈ s, p i := by
    apply sum_congr rfl
    intro i hi
    simp only [(start i hi).1,(start i hi).2,one_pow,mul_one]
  have hn : 0 ≤ U n := by
    apply sum_nonneg
    intro i hi
    have hpos : ∀ j ≤ n, 0 ≤ m j i := by
      intro j
      induction j with
      | zero => intro _;rw [(start i hi).1];norm_num
      | succ j ih =>
        intro h
        rw [step j (by omega)]
        exact le_min (ih (by omega)) (hy j (by omega) i hi)
    exact mul_nonneg (hp _ hi) (mul_nonneg (pow_nonneg (hpos n le_rfl) 17) (hz n le_rfl i hi))
  rw [← h₀]
  refine le_trans (le_add_of_nonneg_right hn) (budget b
    (fun j => ∑ i ∈ s, p i*(m j i-m (j+1) i)) U n ?_)
  intro j hj
  have h := average s p (m j) (y j) (z (j+1)) (z j) (b j) hp
    (hy j hj) (hz (j+1) (by omega)) (he j hj) (hm j hj)
  simpa only [U,step j hj] using h

/-- A bound on the ratio of consecutive profiles suffices. -/
theorem convert (v w c z : ℝ) (hv0 : 0 ≤ v) (hv : v ≤ 1) (hw : v ≤ c*w) (hz : 0 ≤ z) :
    v ≤ c*w*z + max 0 (1-z) := by
  have h := mul_le_mul_of_nonneg_right hw hz
  rcases le_total z 1 with h₁ | h₁
  · have h₂ := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h₁)
    linarith only [h,h₂,le_max_right 0 (1-z)]
  · have h₂ := mul_le_mul_of_nonneg_left h₁ hv0
    linarith only [h,h₂,le_max_left 0 (1-z)]


end Bellman
namespace Clipped


/-- The sharp hinge bound comes from telescoping squared polynomials. -/
theorem tangent (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (n:ℝ) * x^(n+1) - ((n:ℝ)+1)*x^n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have he : ((n:ℝ)+1)*x^(n+1+1) - ((n:ℝ)+1+1)*x^(n+1) + 1 =
        ((n:ℝ)*x^(n+1) - ((n:ℝ)+1)*x^n + 1) +
        ((n:ℝ)+1)*x^n*(x-1)^2 := by ring
    rw [he]
    exact add_nonneg ih (by positivity)

theorem hinge (x : ℝ) (hx : 0 ≤ x) :
    44 * (1-x) * x^16 ≤ 1 := by
  have h := tangent 16 (17*x/16) (by positivity)
  norm_num at h
  linarith only [h]

/-- Clipped values along one fixed path, first including the zero-time payoff. -/
def clip (f : ℕ → ℝ) : ℕ → ℝ
| 0 => f 0
| n+1 => min (clip f n) (f (n+1))

theorem lower (f : ℕ → ℝ) (n : ℕ) (z : ℝ)
    (h : ∀ i ≤ n, z ≤ f i) : z ≤ clip f n := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih =>
      exact le_min (ih fun i hi => h i (by omega)) (h _ (by omega))

theorem upper (f : ℕ → ℝ) {i n : ℕ} (h : i ≤ n) : clip f n ≤ f i := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact le_rfl
  | succ n ih =>
    by_cases hi : i=n+1
    · subst i; exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (ih (by omega))

theorem tail (f g : ℕ → ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ i ≤ n, f (i+1) = r*g i) :
    clip f (n+1) ≤ r * clip g n := by
  induction n with
  | zero =>
    have h := upper f (i:=1) (n:=1) le_rfl
    simpa only [clip] using h.trans_eq (he 0 le_rfl)
  | succ n ih =>
    rw [show clip g (n+1) = min (clip g n) (g (n+1)) from rfl,
        mul_min_of_nonneg _ _ hr]
    apply le_min
    · exact (min_le_left _ _).trans (ih fun i hi => he i (by omega))
    · exact (min_le_right _ _).trans_eq (he _ le_rfl)

/-- Averages may use any joint path law. -/
theorem split {I J : Type} (s : Finset I) (t : Finset J)
    (f : I → J → ℕ → ℝ) (g : I → J → ℕ → ℝ)
    (n : ℕ) (r a b : I → ℝ) (p : I → J → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hp : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ p i j)
    (he : ∀ i ∈ s, ∀ j ∈ t, ∀ k ≤ n, f i j (k+1) = r i * g i j k)
    (hw : ∀ i ∈ s, a i * r i = b i) :
    ∑ i ∈ s, a i * ∑ j ∈ t, p i j * clip (f i j) (n+1) ≤
    ∑ i ∈ s, b i * ∑ j ∈ t, p i j * clip (g i j) n := by
  apply sum_le_sum
  intro i hi
  rw [mul_sum, mul_sum, ← hw i hi]
  apply sum_le_sum
  intro j hj
  calc
    _ ≤ a i * (p i j * (r i * clip (g i j) n)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (tail _ _ _ _ (hr i hi) (he i hi j hj)) (hp i hi j hj)) (ha i hi)
    _ = _ := by ring

theorem decrement (f : ℕ → ℝ) (hf : f 0 = 1) (n : ℕ)
    (h : 0 < f (n+1)) :
    44 * (clip f n - clip f (n+1)) * f (n+1)^16 ≤ 1 := by
  have h0 := upper f (i:=0) (n:=n) (by omega)
  rw [hf] at h0
  rw [show clip f (n+1) = min (clip f n) (f (n+1)) from rfl]
  rcases le_total (clip f n) (f (n+1)) with h1 | h1
  · rw [min_eq_left h1]; norm_num
  · rw [min_eq_right h1]
    exact le_trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right h0 _) (by norm_num)) (by positivity))
      (hinge _ h.le)
end Clipped
#print axioms Bellman.finite

def e (t : ℝ) : ℝ := (2:ℝ)^t

theorem e_pos (t : ℝ) : 0 < e t := by unfold e; positivity

theorem e_mono {s t : ℝ} (h : s ≤ t) : e s ≤ e t :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem e_add (s t : ℝ) : e (s+t) = e s * e t :=
  Real.rpow_add (by norm_num : (0:ℝ)<2) _ _

theorem e_neg (t : ℝ) : e (-t) = (e t)⁻¹ :=
  Real.rpow_neg (by norm_num : (0:ℝ)≤2) t

theorem e_nat (n : ℕ) : e n = (2:ℝ)^n := Real.rpow_natCast _ _

theorem power_top {x y t : ℝ} (m n : ℕ) (h : 1 ≤ x) (hy : 0 ≤ y)
    (hn : n ≠ 0) (ht : t*n ≤ m) (hp : x^m ≤ y^n) : x^t ≤ y := by
  have hx : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one h
  apply (pow_le_pow_iff_left₀ (by positivity) hy hn).mp
  rw [← Real.rpow_mul_natCast hx.le]
  exact (Real.rpow_le_rpow_of_exponent_le h ht).trans
    (by rw [Real.rpow_natCast];exact hp)

theorem power_bottom {x y t : ℝ} (m n : ℕ) (h : 1 ≤ x) (hy : 0 ≤ y)
    (hn : n ≠ 0) (ht : (m:ℝ) ≤ t*n) (hp : y^n ≤ x^m) : y ≤ x^t := by
  have hx : (0:ℝ) < x := lt_of_lt_of_le zero_lt_one h
  apply (pow_le_pow_iff_left₀ hy (by positivity) hn).mp
  rw [← Real.rpow_mul_natCast hx.le]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h ht)
  rw [Real.rpow_natCast]; exact hp

def d (c : ℝ) : ℝ := e c / (2 - e c)
def c₀ : ℝ := 1/20
def α₀ : ℝ := 646756/10^8
def κ₀ : ℝ := 167110/10^8
def p₀ : ℝ := 69150458199/10^8

theorem first_bounds :
    1035264/10^6 ≤ e c₀ ∧ e c₀ ≤ 1035265/10^6 ∧
    10564/10000 ≤ (3:ℝ)^c₀ ∧ (3:ℝ)^c₀ ≤ 105647/100000 ∧
    e (201*κ₀) ≤ 1266/1000 := by
  unfold e c₀ κ₀
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply power_bottom 1 20 <;> norm_num
  · apply power_top 1 20 <;> norm_num
  · apply power_bottom 1 20 <;> norm_num
  · apply power_top 1 20 <;> norm_num
  · apply power_top 17 50 <;> norm_num

theorem d₀_bounds : 10731/10000 ≤ d c₀ ∧ d c₀ ≤ 107311/100000 := by
  obtain ⟨h,k,-⟩ := first_bounds
  have hp : 0 < 2-e c₀ := by linarith only [k]
  unfold d
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> linarith only [h,k]

theorem scaled_mean {μ : ℝ} (h :
    (4727783172326704:ℝ)*(1+e c₀/2) ≤ μ * 3^21 * 1140162560) :
    6016/10^7 ≤ μ := by
  linarith only [h, first_bounds.1]

def shift₀ : ℝ := (192:ℝ)/3^22 * ((3:ℝ)^c₀)^21 * e (1-c₀) * d c₀

theorem shift_small : shift₀ ≤ 2/10^7 := by
  have h : ((3:ℝ)^c₀)^21 ≤ 9 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    apply power_top 2 1 <;> norm_num [c₀]
  have h1 : e (1-c₀) ≤ 2 := (e_mono (show 1-c₀ ≤ 1 by norm_num [c₀])).trans_eq
    (by norm_num [e])
  have h2 : 0 ≤ d c₀ := by linarith only [d₀_bounds.1]
  unfold shift₀
  refine le_trans ?_ (show (192:ℝ)/3^22 * 9 * 2 * (107311/100000) ≤ 2/10^7 by norm_num)
  have he := e_pos (1-c₀)
  gcongr
  exact d₀_bounds.2

theorem first_factor : 3 * (10564/10000) ≤ ((3:ℝ)^c₀)^21 := by
  have h : ((3:ℝ)^c₀)^21 = 3*(3:ℝ)^c₀ := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),
        show c₀ * (↑(21:ℕ):ℝ) = 1+c₀ by norm_num [c₀],
        Real.rpow_add (by norm_num : (0:ℝ)<3), Real.rpow_one]
  rw [h]
  exact mul_le_mul_of_nonneg_left first_bounds.2.2.1 (by norm_num)

theorem opening_lower (μ θ : ℝ) (hμ : 6016/10^7 ≤ μ) (ht : 201/200 ≤ θ) :
    214000000/10^12 ≤
       μ * θ * ((3:ℝ)^c₀)^21 *
           ((d c₀ - (3:ℝ)^c₀) - e (201*κ₀) * ((d c₀-1)/17)) / (2*c₀) - shift₀ := by
  obtain ⟨hd,hu⟩ := d₀_bounds
  have hθ : 0 ≤ θ := by linarith only [ht]
  have hμ' : 0 ≤ μ := by linarith only [hμ]
  have h3 := first_bounds.2.2.2.1
  have hz := first_bounds.2.2.2.2
  have hb := mul_le_mul hz
      (show (d c₀-1)/17 ≤ ((107311:ℝ)/100000-1)/17 by linarith only [hu])
      (by linarith only [hd]) (by norm_num)
  have hk : (1118:ℝ)/100000 ≤
      (d c₀-(3:ℝ)^c₀) - e (201*κ₀)*((d c₀-1)/17) := by
    linarith only [hd,h3,hb]
  have hprod := mul_le_mul (mul_le_mul (mul_le_mul hμ ht (by norm_num) hμ')
      first_factor (by norm_num) (by positivity)) hk (by norm_num) (by positivity)
  rw [show (2:ℝ)*c₀ = 1/10 by norm_num [c₀]]
  linarith only [hprod,shift_small]

theorem d_bound {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 72/1000) :
    1 ≤ d c ∧ d c ≤ 112/100 := by
  have he : e c ≤ 1055/1000 := by
    unfold e
    apply power_top 1 13
    · norm_num
    · norm_num
    · decide
    · push_cast;linarith only [hu]
    · norm_num
  have h0 : 1 ≤ e c := by simpa [e] using e_mono hc
  have hp : 0 < 2-e c := by linarith only [he]
  unfold d
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [he,h0]

#print axioms opening_lower
#print axioms d_bound

/-- All decimals here are rational constants, in the order of the carry receipt. -/
structure Row where
  prev : ℝ
  c : ℝ
  α : ℝ
  κ : ℝ
  r : ℝ
  q : ℝ
  t : ℝ
  b : ℝ
  B : ℝ
  p : ℝ

def first : Row :=
  ⟨0.05,0.055,0.007524,0.00240048,0.00204671,0.00181845,942,
    74.10492950,73.68492950,685.50307165⟩
def second : Row :=
  ⟨0.055,0.062,0.00977,0.00447115,0.00406108,0.00360835,2209,
    148.54191320,148.12691320,685.50344125⟩
def third : Row :=
  ⟨0.062,0.072,0.0122,0.00664046,0.00714377,0.00626856,3871,
    267.00317707,253.00317707,685.50440845⟩

def Row.slope (w : Row) : ℝ := 16*(w.α-w.κ)
def Row.shiftExp (w : Row) : ℝ :=
  max 0 (w.prev-16*(w.c-w.prev-w.r)) * 14233 - w.b
def Row.tritExp (w : Row) : ℝ := max 0 (1.585*w.c-w.slope)*8980 - w.B
def Row.fastExp (w : Row) : ℝ :=
  14233*(0.53534 - (1-w.c) + max ((0.465-w.r)*w.q/w.r)
      ((0.437705-w.κ)*w.q/w.κ))-w.B

structure Admissible (w : Row) : Prop where
  low : 0.05 ≤ w.prev
  monotone : w.prev ≤ w.c
  high : w.c ≤ 0.072
  b : 70 ≤ w.b
  B : 70 ≤ w.B
  gap : w.prev*w.t-w.b ≤ -27
  record : w.tritExp ≤ -27
  growth : 0.08 ≤ w.slope
  change : w.shiftExp ≤ -35
  speed : w.fastExp ≤ -50
  time : w.q*14233/w.κ ≤ 15000
  rpos : 0 < w.r
  kpos : 0 < w.κ
  root : w.prev+w.r < w.c
  bound : w.c*14274-w.B-w.q*14233 ≤ w.p
  compare : w.p+6 ≤ 69150458199/10^8

theorem first_ok : Admissible first := by
  constructor <;> norm_num [Row.tritExp,Row.slope,Row.fastExp,Row.shiftExp,first,
    max_def]

theorem second_ok : Admissible second := by
  constructor <;> norm_num [Row.tritExp,Row.slope,Row.fastExp,Row.shiftExp,second,
    max_def]

theorem third_ok : Admissible third := by
  constructor <;> norm_num [Row.tritExp,Row.slope,Row.fastExp,Row.shiftExp,third,
    max_def]

theorem schedule :
    first.b = 0.00167110*(44346-1) ∧
    first.B = first.b-0.420 ∧
    second.b = first.B+first.κ*(74727-44346)+first.r*first.t ∧
    second.B = second.b-0.415 ∧
    third.b = second.B+second.κ*(99308-74727)+second.r*second.t ∧
    third.B = third.b-14 ∧
    11637+99308+24975 = (135920 : ℕ) ∧
    241*(14233-3871+1) ≤ (100*24975 : ℕ) ∧
    241*415 > (100000:ℕ) := by
  norm_num [first,second,third]

theorem affine_price (w : Row) (hw : Admissible w) {j : ℝ}
    (hj : 0 ≤ j) (hj' : w.κ*j ≤ w.q*14233) :
    -w.B+(0.53534-(1-w.c))*14233+(0.437705-w.κ)*j+
      (0.465-w.r)*(w.q*14233-w.κ*j)/w.r ≤ -50 := by
  let f := fun (x : ℝ) => -w.B+(0.53534-(1-w.c))*14233+
      (0.437705-w.κ)*x+(0.465-w.r)*(w.q*14233-w.κ*x)/w.r
  let p := w.q*14233/w.κ
  have h0 : f 0 ≤ w.fastExp := by
    have h := le_max_left ((0.465-w.r)*w.q/w.r) ((0.437705-w.κ)*w.q/w.κ)
    calc
      f 0 = 14233*(0.53534-(1-w.c)+(0.465-w.r)*w.q/w.r)-w.B := by unfold f; ring
      _ ≤ _ := by unfold Row.fastExp; linarith only [h]
  have hk := hw.kpos
  have hp : f p ≤ w.fastExp := by
    have h := le_max_right ((0.465-w.r)*w.q/w.r) ((0.437705-w.κ)*w.q/w.κ)
    calc
      f p = 14233*(0.53534-(1-w.c)+(0.437705-w.κ)*w.q/w.κ)-w.B := by
        unfold f p
        rw [mul_div_cancel₀ _ hk.ne', sub_self, mul_zero, zero_div]
        ring
      _ ≤ _ := by unfold Row.fastExp; linarith only [h]
  have hle : j ≤ p := (le_div_iff₀ hk).mpr (by rw [mul_comm]; exact hj')
  have ha : f j = f 0 + (0.437705-w.κ-(0.465-w.r)*w.κ/w.r)*j := by
    unfold f;ring
  have hb : f p = f 0 + (0.437705-w.κ-(0.465-w.r)*w.κ/w.r)*p := by
    unfold f;ring
  change f j ≤ -50
  rcases le_total (0.437705-w.κ-(0.465-w.r)*w.κ/w.r) 0 with h|h
  · exact (show f j ≤ f 0 by
      rw [ha];exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h hj)).trans
        (h0.trans hw.speed)
  · exact (show f j ≤ f p by
      rw [ha,hb];exact add_le_add_right (mul_le_mul_of_nonneg_left hle h) _).trans
        (hp.trans hw.speed)

#print axioms first_ok
#print axioms second_ok
#print axioms third_ok
#print axioms schedule
#print axioms affine_price

/-- The finite low-age input needed here. -/
def Low : Prop :=
  ∀ z : ℕ, Odd z → z < 3^23 → ∃ i ≤ 11637, collatzAccel^[i] z = 1

theorem odd_iter {x : ℕ} (ho : Odd x) (n : ℕ) : Odd (collatzAccel^[n] x) := by
  cases n with
  | zero => exact ho
  | succ k => rw [Function.iterate_succ_apply']; exact odd_collatzAccel _

theorem age_step (x : ℕ) (ho : Odd x) :
    collatzAccel x + 1 ≤ 2 * (x+1) := by
  have h := two_pow_mul_collatzAccel x
  have hz : padicValNat 2 (3*x+1) ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at h
    have ha := Nat.odd_iff.mp (odd_collatzAccel x)
    have hx := Nat.odd_iff.mp ho
    omega
  have hle : 2 * collatzAccel x ≤ 3*x+1 := by
    calc
      _ = 2^1 * collatzAccel x := by rw [pow_one]
      _ ≤ 2^padicValNat 2 (3*x+1) * collatzAccel x :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := h
  omega

theorem age_growth {x : ℕ} (ho : Odd x) (n : ℕ) :
    collatzAccel^[n] x + 1 ≤ 2^n*(x+1) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (age_step _ (odd_iter ho i)).trans (Nat.mul_le_mul_left 2 ih)

theorem low_last {z : ℕ} (ho : Odd z) (hz : z < 3^23) (low : Low) (n : ℕ) :
    collatzAccel^[n] z < 2^14233 := by
  obtain ⟨k,hk,he⟩ := low z ho hz
  by_cases h : n < k
  · have h1 : collatzAccel^[n] z + 1 ≤ 2^11637 * 3^23 :=
      (age_growth ho n).trans (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (h.le.trans hk)) hz)
    exact lt_of_lt_of_le (Nat.lt_of_succ_le h1) (by decide +kernel)
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [add_comm, Function.iterate_add_apply, he, Function.iterate_fixed collatzAccel_one]
    decide +kernel

/-- A segment of the last stage read in the inverse direction. -/
structure CreditSegment (z j : ℕ) where
  val : ℕ → ℕ
  count : ℕ → ℕ
  begin_high : 2^3871 ≤ val 0
  finish : val j = z
  zero : count 0 = 0
  speed : ∀ i ≤ j, 2*i ≤ count i
  edge : ∀ i < j, ∃ gap : ℕ, 0 < gap ∧ count (i+1) = count i + gap ∧
    3*val (i+1)+1 = 2^gap * val i

/-- Without fractions, the total offset after j inverse letters is
bounded by (1 - (3/4)^j) times the leading scale. -/
theorem credit_growth {z j : ℕ} (w : CreditSegment z j) :
    2^(2*j)*2^3870 ≤ 3^j * z := by
  have h : ∀ i ≤ j, 4^i * (2^(w.count i) * (w.val 0 - 1)) + 3^i*2^(w.count i) ≤
          4^i*(3^i * w.val i) := by
    intro i hi
    induction i with
    | zero =>
      have hp : 0 < w.val 0 := lt_of_lt_of_le (Nat.two_pow_pos _) w.begin_high
      simp only [w.zero,pow_zero,one_mul];omega
    | succ i ih =>
      obtain ⟨g,_,hg,he⟩ := w.edge i hi
      have hstep := Nat.mul_le_mul_left (4*2^g) (ih (Nat.le_of_succ_le hi))
      have hsize : 4^(i+1) ≤ 2^(w.count (i+1)) := by
        rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (w.speed _ hi)
      have hl := Nat.mul_le_mul_left (3^i) hsize
      have he' := congrArg (fun u => 4^(i+1)*3^i*u) he
      rw [pow_succ 4] at he'
      rw [hg,pow_add 2,pow_succ 4] at hl
      rw [hg,pow_add 2,pow_succ 4,pow_succ 3]
      linarith only [hstep,hl,he']
  have h2 : 2^3870 ≤ w.val 0 - 1 := by
    apply Nat.le_sub_of_add_le
    exact le_trans (by decide +kernel : 2^3870+1 ≤ (2:ℕ)^3871) w.begin_high
  have hg := h j le_rfl
  rw [← w.finish]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (w.speed j le_rfl)) h2).trans ?_
  exact Nat.le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) hg)
    (by positivity : (0:ℕ)<4^j)

/-- Boundary information for one first high crossing. The endpoint was
reached across an edge of length at most 42. -/
structure Origin (x : ℕ) : Prop where
  odd : Odd x
  unit : x % 3 ≠ 0
  high : 2^14233 ≤ x
  gap : ∃ g ≤ 42, 3*x+1 = 2^g * collatzAccel x
  descent : ∃ n : ℕ, 0 < n ∧ collatzAccel^[n] x < 3^23 ∧
    (∀ j : ℕ, 0 < j → j ≤ n → collatzAccel^[j] x < 2^14233) ∧
    (∀ j : ℕ, 0 < j → 99308+j < n →
      Nonempty (CreditSegment (collatzAccel^[n-(99308+j)] x) j))

theorem Origin.height {x : ℕ} (o : Origin x) : 2^14233 ≤ x ∧ x < 2^14274 := by
  obtain ⟨n,hn,_,h,_⟩ := o.descent
  obtain ⟨g,hg,he⟩ := o.gap
  have hp : collatzAccel x < 2^14233 := h 1 (by decide) hn
  have hw : 3*x+1 ≤ 2^42*2^14233 :=
    he.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hg) hp.le)
  have h₁ : (2:ℕ)^42*2^14233 ≤ 3*2^14274 := by decide +kernel
  exact ⟨o.high, (Nat.mul_lt_mul_left (by decide : 0 < 3)).mp
    (Nat.lt_of_succ_le (hw.trans h₁))⟩

theorem Origin.settles {x : ℕ} (o : Origin x) (low : Low) :
    (∃ j ≤ 135920, collatzAccel^[j] x = 1) ∧
    (∀ j : ℕ, 0 < j → collatzAccel^[j] x < 2^14233) := by
  obtain ⟨n,_,hz,h,hc⟩ := o.descent
  have hbound : n ≤ 99308+24975 := by
    by_contra hn
    have hs := lt_of_not_ge hn
    obtain ⟨w⟩ := hc 24975 (by decide) hs
    have hu := h (n-(99308+24975)) (Nat.sub_pos_of_lt hs) (Nat.sub_le _ _)
    have hu' := Nat.mul_lt_mul_of_pos_left hu
        (by positivity : (0:ℕ) < 3^24975)
    have hbad : (3:ℕ)^24975 * 2^14233 ≤ 2^(2*24975)*2^3870 := by decide +kernel
    exact (not_le_of_gt hu') (hbad.trans (credit_growth w))
  have ho := odd_iter o.odd n
  obtain ⟨j,hj,he⟩ := low _ ho hz
  constructor
  · exact ⟨j+n,by omega,by rw [Function.iterate_add_apply,he]⟩
  · intro i hi
    rcases le_total i n with hle|hle
    · exact h i hi hle
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
      rw [add_comm,Function.iterate_add_apply]
      exact low_last ho hz low r

#print axioms credit_growth
#print axioms Origin.settles
#print axioms Origin.height

/-- Rational upper charges for each of the three changes of price.
The third stage has no low exit, so its actual low term may be dropped. -/
def Row.drop (w : Row) : ℝ := e (-w.b) + e (w.prev*w.t - w.b) / w.prev
def Row.lowExit (w : Row) : ℝ := e (-w.B)*(1+(3:ℝ)^(23*w.c)/w.c)
def Row.change (w : Row) : ℝ := 14234*e w.shiftExp/(44*(e w.slope-1))
def Row.bell (w : Row) : ℝ := 9*e w.tritExp * (3:ℝ)^(22*w.c) *
  (d w.c-1)/(34*w.c)
def Row.fast (w : Row) : ℝ := 88*15000*e w.fastExp

theorem e_down (k : ℕ) {x : ℝ} (h : x ≤ -(k:ℝ)) :
    e x ≤ ((2:ℝ)^k)⁻¹ := (e_mono h).trans_eq (by rw [e_neg,e_nat])

theorem Admissible.costs {w : Row} (hw : Admissible w) :
    w.drop ≤ 150000/10^12 ∧ w.change ≤ 190000/10^12 ∧
    w.bell ≤ 45000/10^12 ∧ w.lowExit ≤ 1/10^12 ∧ w.fast ≤ 1200/10^12 := by
  have hprev : 0 < w.prev := by linarith only [hw.low]
  have hc : 0 < w.c := hprev.trans_le hw.monotone
  have hlo : 0.05 ≤ w.c := hw.low.trans hw.monotone
  have hpow22 : (3:ℝ)^(22*w.c) ≤ 9 := by
    apply power_top 2 1 <;> norm_num
    linarith only [hw.high]
  have hpow23 : (3:ℝ)^(23*w.c) ≤ 9 := by
    apply power_top 2 1 <;> norm_num
    linarith only [hw.high]
  have hb := e_down 70 (show -w.b ≤ -(↑(70:ℕ):ℝ) by
    push_cast; linarith only [hw.b])
  have hB := e_down 70 (show -w.B ≤ -(↑(70:ℕ):ℝ) by
    push_cast; linarith only [hw.B])
  have hd : 1.05 ≤ e w.slope := by
    unfold e
    apply power_bottom 2 25 <;> norm_num
    linarith only [hw.growth]
  obtain ⟨hD,hD'⟩ := d_bound hc.le (by linarith only [hw.high])
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hf := e_down 27 (show w.prev*w.t-w.b ≤ -(↑(27:ℕ):ℝ) by
      simpa using hw.gap)
    have hl : e (w.prev*w.t-w.b)/w.prev ≤ 149999/10^12 := by
      rw [div_le_iff₀ hprev]
      norm_num at hf
      linarith only [hf,hw.low]
    unfold Row.drop
    norm_num at hb
    linarith only [hb,hl]
  · have hs := e_down 35 (show w.shiftExp ≤ -(↑(35:ℕ):ℝ) by
      simpa using hw.change)
    have hp : 0 < 44*(e w.slope - 1) := by linarith only [hd]
    unfold Row.change
    rw [div_le_iff₀ hp]
    norm_num at hs
    linarith only [hd,hs]
  · have hr := e_down 27 (show w.tritExp ≤ -(↑(27:ℕ):ℝ) by
      simpa using hw.record)
    have hleft : 9*e w.tritExp * (3:ℝ)^(22*w.c)*(d w.c-1) ≤
        9*((2:ℝ)^27)⁻¹ * 9 * (0.12) := by
      have hpos := e_pos w.tritExp
      have h0 : 0 ≤ d w.c-1 := sub_nonneg.mpr hD
      gcongr
      linarith only [hD']
    unfold Row.bell
    rw [div_le_iff₀ (by positivity : 0 < 34*w.c)]
    norm_num at hleft
    linarith only [hleft,hlo]
  · have ht : (3:ℝ)^(23*w.c)/w.c ≤ 180 := by
      rw [div_le_iff₀ hc]
      linarith only [hpow23,hlo]
    have hu := mul_le_mul hB (add_le_add_right ht 1)
      (by positivity) (by positivity)
    unfold Row.lowExit
    exact hu.trans (by norm_num)
  · have hf := e_down 50 (show w.fastExp ≤ -(↑(50:ℕ):ℝ) by
      simpa using hw.speed)
    unfold Row.fast
    norm_num at hf
    linarith only [hf]

/-- Formula (14) in conditional form. At each step a disintegration into
a finite earlier partitionRows and its three equiprobable next trits is supplied. -/
structure Release (before after : ℝ) where
  partitionRows : Finset ℕ
  coeff : ℕ → ℝ
  price : ℕ → ℕ → ℝ
  coeff_nonneg : ∀ i ∈ partitionRows, 0 ≤ coeff i
  allowed : ∀ i ∈ partitionRows, (∑ j ∈ range 3, price i j ^ 16) ≤ 3
  prior : before = ∑ i ∈ partitionRows, coeff i
  next : after = ∑ i ∈ partitionRows, coeff i * (∑ j ∈ range 3, price i j ^ 16) / 3

theorem Release.le {before after : ℝ} (r : Release before after) : after ≤ before := by
  refine r.next.trans_le (le_trans ?_ r.prior.ge)
  refine sum_le_sum fun i hi => ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<3)]
  exact mul_le_mul_of_nonneg_left (r.allowed i hi) (r.coeff_nonneg i hi)

/-- The initial density factor is included in the nonnegative path weights. -/
structure Records (s μ : ℝ) where
  paths : Finset ℕ
  p : ℕ → ℝ
  m : ℕ → ℕ → ℝ
  z : ℕ → ℕ → ℝ
  y : ℕ → ℕ → ℝ
  nonneg : ∀ i ∈ paths, 0 ≤ p i
  total : (∑ i ∈ paths, p i) ≤ μ
  zpos : ∀ j ≤ 8980, ∀ i ∈ paths, 0 ≤ z j i
  ypos : ∀ j < 8980, ∀ i ∈ paths, 0 ≤ y j i
  ratio : ∀ j < 8980, ∀ i ∈ paths, e (s*(j+1:ℕ)) = (y j i)^16*z (j+1) i
  step : ∀ j < 8980, ∀ i, m (j+1) i = min (m j i) (y j i)
  release : ∀ j < 8980, Release
    (∑ i ∈ paths, p i*((m j i)^17*z j i))
    (∑ i ∈ paths, p i*((m j i)^17*z (j+1) i))
  start : ∀ i ∈ paths, m 0 i = 1 ∧ z 0 i = 1

def Records.delta {s μ : ℝ} (r : Records s μ) (j : ℕ) : ℝ :=
  ∑ i ∈ r.paths, r.p i*(r.m j i-r.m (j+1) i)

theorem Records.nonnegative {s μ : ℝ} (r : Records s μ)
    (j : ℕ) (hj : j < 8980) : 0 ≤ r.delta j := by
  apply sum_nonneg
  intro i hi
  rw [r.step j hj i]
  exact mul_nonneg (r.nonneg i hi) (sub_nonneg.mpr (min_le_left _ _))

theorem Records.bound {s μ : ℝ} (r : Records s μ) :
    (∑ j ∈ range 8980, e (s*(j+1:ℕ)) * r.delta j) ≤ μ/17 := by
  have h := Bellman.finite r.paths r.p (fun j => e (s*(j+1:ℕ))) r.m r.z r.y 8980
    r.nonneg r.zpos r.ypos r.ratio r.step (fun j hj => (r.release j hj).le) r.start
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<17),mul_comm]
  exact h.trans r.total

def Records.cost {s μ : ℝ} (r : Records s μ) (c b : ℝ) : ℝ :=
  ∑ j ∈ range 8980, e (1.585*c*(j+1:ℕ) - b) * r.delta j

theorem Records.cost_bound {s μ c b q : ℝ} (r : Records s μ)
    (h : ∀ j : ℕ, j < 8980 → 1.585*c*(j+1:ℕ)-b ≤ q + s*(j+1:ℕ)) :
    r.cost c b ≤ e q * (μ/17) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left r.bound (e_pos q).le)
  rw [mul_sum]
  exact sum_le_sum fun j hj => by
    rw [← mul_assoc, ← e_add]
    exact mul_le_mul_of_nonneg_right (e_mono (h j (mem_range.mp hj)))
      (r.nonnegative j (mem_range.mp hj))

theorem Row.record_upper (w : Row) (r : Records w.slope 1) :
    r.cost w.c w.B ≤ e w.tritExp * (1/17) := by
  apply r.cost_bound
  intro j hj
  have h1 : ((j+1:ℕ):ℝ) ≤ 8980 := by exact_mod_cast (Nat.succ_le_iff.mpr hj)
  have h2 := mul_le_mul
    (le_max_right (0:ℝ) (1.585*w.c-w.slope)) h1 (by positivity) (le_max_left _ _)
  unfold Row.tritExp
  linarith only [h2]

def Row.trit (w : Row) (r : Records w.slope 1) : ℝ :=
  9*r.cost w.c w.B * (3:ℝ)^(22*w.c) * (d w.c-1)/(2*w.c)

theorem Row.trit_bound (w : Row) (hw : Admissible w) (r : Records w.slope 1) :
    w.trit r ≤ w.bell := by
  have hc : 0 < w.c := by linarith only [hw.low,hw.monotone]
  have hp := sub_nonneg.mpr (d_bound hc.le (by linarith only [hw.high])).1
  unfold Row.trit Row.bell
  calc
    _ ≤ 9*(e w.tritExp * (1/17)) * (3:ℝ)^(22*w.c) * (d w.c-1)/(2*w.c) := by
      gcongr
      exact w.record_upper r
    _ = _ := by ring

#print axioms Admissible.costs
#print axioms Row.trit_bound

/-! Real ages in the initial increment loss. -/
def lateSlope : ℝ := 16*(α₀-κ₀)
def activeLoss (h : ℝ) : ℝ := 1.585*c₀*h + 201*κ₀ - 1.5*κ₀*h
def earlyExp (h : ℝ) : ℝ :=
  44 + (0.53534-0.950)*(1.58496*(21+h)) + 0.437705*(1.5*h-200)
def fast₀ : ℝ :=
  44 + (0.53534-0.950)*14233 + 0.437705*(0.9473*14233-200)

theorem late_rate : 1.585*c₀ ≤ lateSlope+1.5*κ₀ := by
  norm_num [c₀,lateSlope,κ₀,α₀]

theorem late_event (u h : ℝ) (hu : 1.5*h-200 ≤ u) :
    e (-κ₀*(u-1)) * e (1.585*c₀*h) ≤ e (activeLoss h) := by
  rw [← e_add]
  exact e_mono (by unfold activeLoss κ₀;linarith only [hu])

def unpaid (b : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, e (b-0.437705*j)

theorem age_ratio : e (-0.437705) ≤ 4/5 := by
  have h : 5/4 ≤ e 0.437705 := by
    unfold e
    apply power_bottom 2 5 <;> norm_num
  rw [e_neg,inv_le_iff_one_le_mul₀ (e_pos _)]
  linarith only [h]

theorem unpaid_bound (b : ℝ) (n : ℕ) : unpaid b n ≤ 5*e b := by
  have h : unpaid b n + 5*e (b-0.437705*n) ≤ 5*e b := by
    induction n with
    | zero => simp [unpaid]
    | succ n ih =>
      have hs := mul_le_mul_of_nonneg_left age_ratio (e_pos (b-0.437705*n)).le
      have eq : unpaid b (n+1) = unpaid b n + e (b-0.437705*n) :=
        sum_range_succ _ _
      rw [eq,Nat.cast_add,Nat.cast_one,
        show b-0.437705*((n:ℝ)+1) = b-0.437705*n + -0.437705 by ring,e_add]
      linarith only [ih,hs]
  linarith only [h,e_pos (b-0.437705*n)]

def earlyCharge : ℝ :=
  ∑ j ∈ range 8980, unpaid (earlyExp (j+1:ℕ)) 135920

theorem early_small : earlyCharge ≤ 1/2^40 := by
  have h : earlyCharge ≤ ∑ _j ∈ range 8980, 5*((2:ℝ)^57)⁻¹ := by
    apply sum_le_sum
    intro j _
    have hu : earlyExp (j+1:ℕ) ≤ -(↑(57:ℕ):ℝ) := by
      have hp : (0:ℝ) ≤ ↑(j+1:ℕ) := by positivity
      unfold earlyExp
      linarith only [hp]
    exact (unpaid_bound _ _).trans (mul_le_mul_of_nonneg_left
      (e_down 57 hu) (by norm_num))
  exact h.trans (by rw [sum_const,card_range,nsmul_eq_mul];norm_num)

theorem fast₀_small : unpaid fast₀ 135920 ≤ 1/2^40 := by
  have hu : fast₀ ≤ -(↑(43:ℕ):ℝ) := by norm_num [fast₀]
  exact (unpaid_bound _ _).trans
    ((mul_le_mul_of_nonneg_left (e_down 43 hu) (by norm_num : (0:ℝ)≤5)).trans
      (by norm_num))

def initialSignal (μ θ : ℝ) : ℝ :=
  μ * θ * ((3:ℝ)^c₀)^21 * (d c₀-(3:ℝ)^c₀) / (2*c₀) - shift₀

def initialCharge {μ : ℝ} (θ : ℝ) (r : Records lateSlope μ) : ℝ :=
  θ * ((3:ℝ)^c₀)^21 * ((d c₀-1)/(2*c₀)) *
       (∑ j ∈ range 8980, e (activeLoss (j+1:ℕ))*r.delta j)

theorem signal_lower {μ θ : ℝ} (r : Records lateSlope μ)
    (hμ : 6016/10^7 ≤ μ) (ht : 201/200 ≤ θ) :
    214000000/10^12 ≤ initialSignal μ θ - initialCharge θ r := by
  have hl : (∑ j ∈ range 8980, e (activeLoss (j+1:ℕ))*r.delta j) ≤
      e (201*κ₀) * (μ/17) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left r.bound (e_pos _).le)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_assoc, ← e_add]
    refine mul_le_mul_of_nonneg_right (e_mono ?_) (r.nonnegative j (mem_range.mp hj))
    unfold activeLoss
    linarith only [mul_le_mul_of_nonneg_right late_rate
       (by positivity : (0:ℝ) ≤ ↑(j+1:ℕ))]
  have hpos : 0 < θ := by linarith only [ht]
  have hc : 0 < c₀ := by norm_num [c₀]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have hk := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ θ * ((3:ℝ)^c₀)^21 * ((d c₀-1)/(2*c₀)) by positivity)
  unfold initialSignal initialCharge
  refine (opening_lower _ _ hμ ht).trans ?_
  refine le_trans ?_ (sub_le_sub_left hk _)
  exact le_of_eq (by ring)

#print axioms early_small
#print axioms fast₀_small
#print axioms signal_lower

/-- Both bounds in the first-arrival comparison use the same real site. -/
def cap (x : ℕ) (v : ℝ) : ℝ :=
  min (e p₀ / x) (e (p₀-41/20)/x * ((x:ℝ)/(2:ℝ)^14233)^((1:ℝ)/20)*v)

theorem cap_nonneg {x : ℕ} {v : ℝ} (hv : 0 ≤ v) : 0 ≤ cap x v := by
  unfold cap e
  exact le_min (by positivity) (by positivity)

theorem cap_upper {x : ℕ} {u q f v y : ℝ}
    (hu : (x:ℝ)/(2:ℝ)^14233 = e u) (hw : u ≤ 41)
    (_hf : 0 ≤ f) (hf' : f ≤ 1) (_hv : 0 ≤ v)
    (hp : q ≤ p₀-41/20+u/20)
    (hq : e q * f ≤ e (p₀-41/20+u/20)*v)
    (hy : y ≤ e q * f / x) : y ≤ cap x v := by
  refine hy.trans (le_min ?_ ?_)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_right (e_pos q).le hf').trans
      (e_mono (by linarith only [hp,hw]))
  · have he : ((x:ℝ)/(2:ℝ)^14233)^((1:ℝ)/20) = e (u/20) := by
      rw [hu,show u/20 = u*(1/20) by ring]
      exact (Real.rpow_mul (by norm_num : (0:ℝ)≤2) u (1/20)).symm
    rw [he]
    rw [e_add (p₀-41/20)] at hq
    exact (div_le_div_of_nonneg_right hq (by positivity : (0:ℝ)≤x)).trans_eq (by ring)

structure Discharge (x : ℕ) (v y : ℝ) : Prop where
  priced : ∃ u f : ℝ, (x:ℝ)/(2:ℝ)^14233 = e u ∧ u ≤ 41 ∧
    0 ≤ f ∧ f ≤ 1 ∧
    ((∃ age : ℝ, 0.9473*14233-200 ≤ age ∧ f ≤ v ∧
        y ≤ e (c₀*(14233+u)-κ₀*(age-1))*f/x) ∨
      (∃ (w : Row) (j t : ℝ), (w = first ∨ w = second ∨ w = third) ∧
        w.q*14233 ≤ w.κ*j+w.r*t ∧
        y ≤ e (w.c*(14233+u)-w.B-w.κ*j-w.r*t)*f/x))

theorem Discharge.le {x : ℕ} {v y : ℝ} (q : Discharge x v y) (hv : 1/64 ≤ v) :
    y ≤ cap x v := by
  obtain ⟨u,f,hu,hw,hf,hf',alt⟩ := q.priced
  rcases alt with ⟨a,ha,hv',hy⟩|⟨w,j,t,hs,ha,hy⟩
  · have hp : c₀*(14233+u)-κ₀*(a-1) ≤ p₀-41/20+u/20 := by
      unfold c₀ κ₀ p₀
      linarith only [ha]
    exact cap_upper hu hw hf hf' (hf.trans hv') hp
      (mul_le_mul (e_mono hp) hv' hf (e_pos _).le) hy
  · have ho : Admissible w := by
      rcases hs with rfl|rfl|rfl
      · exact first_ok
      · exact second_ok
      · exact third_ok
    have hq : w.c*(14233+u)-w.B-w.κ*j-w.r*t + 6 ≤ p₀-41/20+u/20 := by
      have h1 : (0:ℝ) ≤ w.c - 1/20 := by linarith only [ho.low,ho.monotone]
      have h2 := mul_nonneg h1 (show 0 ≤ 41-u by linarith only [hw])
      unfold p₀
      linarith only [h2,ho.compare,ho.bound,ha]
    have hv' : 0 ≤ v := by linarith only [hv]
    have hx := mul_le_mul_of_nonneg_right (e_mono hq) hv'
    rw [e_add _ 6,show e 6 = 64 by have h6 := e_nat 6; norm_num at h6; exact h6] at hx
    refine cap_upper hu hw hf hf' hv' (by linarith only [hq]) (le_trans ?_ hx) hy
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hf',hv]) (e_pos _).le

#print axioms Discharge.le

/-- Local bookkeeping at one value of the cutoff. Sites include retained
interior vertices, signed boundary terms and any necessary zero accounts.
The owner condition is the non-repetition condition across all four stages. -/
structure Flow (S : Finset ℕ) (v : ℕ → ℝ) where
  sites : Finset ℕ
  due : ℕ → ℝ
  signed : ℕ → ℝ
  loss : ℕ → ℝ
  flow : ℕ → ℕ → ℝ
  high : ℕ → ℕ → ℝ
  owner : ℕ → ℕ
  budget : ∀ x ∈ sites, signed x + (∑ i ∈ sites, flow i x) ≤ due x + loss x
  payment : ∀ x ∈ sites, due x ≤ (∑ i ∈ sites, flow x i) + ∑ y ∈ S, high x y
  unique : ∀ y ∈ S, owner y ∈ sites ∧ ∀ x ∈ sites, x ≠ owner y → high x y = 0
  crossing : ∀ y ∈ S, Discharge y (v y) (high (owner y) y)

variable {A S : Finset ℕ} {v pay : ℕ → ℝ}

theorem Flow.bound (f : Flow S v) (hv : ∀ y ∈ S, 1/64 ≤ v y) :
    (∑ x ∈ f.sites, f.signed x) ≤ (∑ x ∈ f.sites, f.loss x) + ∑ y ∈ S, cap y (v y) := by
  have h := sum_le_sum (s := f.sites) (fun x hx =>
    (f.budget x hx).trans (add_le_add (f.payment x hx) le_rfl))
  simp only [sum_add_distrib] at h
  have hs : (∑ x ∈ f.sites, ∑ y ∈ S, f.high x y) ≤ ∑ y ∈ S, cap y (v y) := by
    rw [sum_comm]
    apply sum_le_sum
    intro y hy
    rw [sum_eq_single_of_mem _ (f.unique y hy).1 (f.unique y hy).2]
    exact (f.crossing y hy).le (hv _ hy)
  rw [sum_comm (s := f.sites) (t := f.sites)] at h
  linarith only [h,hs]

/-- Expectations over a finite common refinement of the cutoffs. -/
structure Law where
  events : Finset ℕ
  weight : ℕ → ℝ
  theta : ℕ → ℝ
  nonneg : ∀ i ∈ events, 0 ≤ weight i
  total : (∑ i ∈ events, weight i) = 1
  support : ∀ i ∈ events, 1 ≤ theta i
  upperHalf : (1:ℝ)/6 ≤ ∑ i ∈ events, weight i * (if 2 ≤ theta i then 1 else 0)

def Law.avg (l : Law) (f : ℕ → ℝ) : ℝ := ∑ i ∈ l.events, l.weight i * f i

def Law.moment (l : Law) : ℝ := l.avg (fun j => (l.theta j)^c₀)

theorem Law.lower (l : Law) : 201/200 ≤ l.moment := by
  have ht : ∑ i ∈ l.events, (l.weight i +
      0.03 * (l.weight i * (if 2 ≤ l.theta i then 1 else 0))) ≤ l.moment := by
    apply sum_le_sum
    intro i hi
    have h : 1 + 0.03 * (if 2 ≤ l.theta i then 1 else 0) ≤ (l.theta i)^c₀ := by
      split
      · rename_i h2
        have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 2) h2
          (by norm_num [c₀] : 0 ≤ c₀)
        have hh' : (1035264:ℝ)/10^6 ≤ (2:ℝ)^c₀ := first_bounds.1
        linarith only [hh,hh']
      · simp only [mul_zero,add_zero]
        exact Real.one_le_rpow (l.support i hi) (by norm_num [c₀])
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h (l.nonneg i hi))
  rw [sum_add_distrib,l.total,← mul_sum] at ht
  linarith only [ht,l.upperHalf]

theorem Law.mono (l : Law) {f g : ℕ → ℝ} (h : ∀ i ∈ l.events, f i ≤ g i) :
    l.avg f ≤ l.avg g :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (l.nonneg i hi)

theorem Law.const (l : Law) (c : ℝ) : l.avg (fun _ => c) = c := by
  rw [Law.avg,← sum_mul,l.total,one_mul]

theorem Law.add (l : Law) (f g : ℕ → ℝ) :
    l.avg (fun i => f i + g i) = l.avg f + l.avg g := by
  simp only [Law.avg,mul_add,sum_add_distrib]

/-- Loss classes are kept separate until after taking expectations. -/
structure Later where
  small : ℕ → ℝ
  replacement : ℕ → ℝ
  trit : ℕ → ℝ
  low : ℕ → ℝ
  short : ℕ → ℝ

def Later.total (t : Later) (i : ℕ) : ℝ :=
  t.small i + t.replacement i + t.trit i + t.low i + t.short i

structure LaterBounds (l : Law) (w : Row) (t : Later) where
  traces : Records w.slope 1
  small : l.avg t.small ≤ w.drop
  replacement : l.avg t.replacement ≤ w.change
  trits : l.avg t.trit ≤ w.trit traces
  low : l.avg t.low ≤ w.lowExit
  short : l.avg t.short ≤ w.fast

theorem LaterBounds.bound {l : Law} {w : Row} {t : Later}
    (b : LaterBounds l w t) (hw : Admissible w) :
    l.avg t.total ≤ 386201/10^12 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hw.costs
  have u := b.trits.trans (w.trit_bound hw b.traces)
  unfold Later.total
  rw [l.add,l.add,l.add,l.add]
  linarith only [b.small,b.replacement,b.low,b.short,u,h₁,h₂,h₃,h₄,h₅]

#print axioms Flow.bound
#print axioms Law.lower
#print axioms LaterBounds.bound

/-- Finite data for the signed boundary, the physical flow and its
componentwise analytic estimates. All weights are before address pruning. -/
structure Accounting (S : Finset ℕ) (pay v : ℕ → ℝ) where
  low : Low
  origins : ∀ x ∈ S, Origin x
  vmin : ∀ x ∈ S, 1/64 ≤ v x
  payEq : ∀ x ∈ S, pay x = cap x (v x)
  law : Law
  step : ℕ → Flow S v
  mean : ℝ
  raw : (4727783172326704:ℝ)*(1+e c₀/2) ≤ mean*3^21*1140162560
  records : Records lateSlope mean
  opening : ℕ → ℝ
  early : ℕ → ℝ
  direct : ℕ → ℝ
  t₁ : Later
  t₂ : Later
  t₃ : Later
  signed : initialSignal mean law.moment ≤
      law.avg (fun i => ∑ x ∈ (step i).sites, (step i).signed x)
  debit : ∀ i ∈ law.events, (∑ x ∈ (step i).sites, (step i).loss x) ≤
      opening i + early i + direct i + t₁.total i + t₂.total i + t₃.total i
  trit0 : law.avg opening ≤ initialCharge law.moment records
  short0 : law.avg early ≤ earlyCharge
  fast0 : law.avg direct ≤ unpaid fast₀ 135920
  turn1 : LaterBounds law first t₁
  turn2 : LaterBounds law second t₂
  turn3 : LaterBounds law third t₃

theorem Accounting.balance (a : Accounting S pay v) :
    initialSignal a.mean a.law.moment ≤
      a.law.avg a.opening + a.law.avg a.early + a.law.avg a.direct +
      a.law.avg a.t₁.total + a.law.avg a.t₂.total + a.law.avg a.t₃.total +
      ∑ x ∈ S, pay x := by
  let f := fun i => a.opening i + a.early i + a.direct i +
    a.t₁.total i + a.t₂.total i + a.t₃.total i + ∑ x ∈ S, pay x
  have h : initialSignal a.mean a.law.moment ≤ a.law.avg f := by
    refine a.signed.trans (a.law.mono ?_)
    intro i hi
    exact ((a.step i).bound a.vmin).trans
      (add_le_add (a.debit i hi) (le_of_eq (sum_congr rfl fun x hx => (a.payEq x hx).symm)))
  unfold f at h
  rw [a.law.add,a.law.add,a.law.add,a.law.add,a.law.add,a.law.add,a.law.const] at h
  exact h

theorem Accounting.net (a : Accounting S pay v) :
    212823458/10^12 ≤ ∑ x ∈ S, pay x := by
  have h₀ := signal_lower a.records (scaled_mean a.raw) a.law.lower
  have h₁ := a.turn1.bound first_ok
  have h₂ := a.turn2.bound second_ok
  have h₃ := a.turn3.bound third_ok
  linarith only [a.balance, a.trit0, a.short0.trans early_small,
    a.fast0.trans fast₀_small,h₀,h₁,h₂,h₃]

def Construction (S : Finset ℕ) (pay v : ℕ → ℝ) : Prop :=
  Nonempty (Accounting S pay v)

theorem crossings (data : Construction S pay v) : Crossings S pay v := by
  obtain ⟨a⟩ := data
  refine ⟨a.net,?_,?_,?_,fun x hx => (a.origins x hx).odd,
    fun x hx => (a.origins x hx).unit,fun x hx => (a.origins x hx).height,
    fun x hx => ((a.origins x hx).settles a.low).2,
    fun x hx => ((a.origins x hx).settles a.low).1⟩
  · intro x hx
    rw [a.payEq x hx]
    exact cap_nonneg ((by norm_num : (0:ℝ) ≤ 1/64).trans (a.vmin x hx))
  · intro x hx
    rw [a.payEq x hx]
    exact min_le_left _ _
  · intro x hx
    rw [a.payEq x hx]
    exact min_le_right _ _

#print axioms Accounting.net
#print axioms crossings

end
end CollatzLocal.Narrow.DensityRoute.Port.Source
end
