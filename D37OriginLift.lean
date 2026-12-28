module
public import D37OriginCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Kernel
variable (k : Kernel) {x b i : ℕ}

def fee (α : ℝ) (x b : ℕ) := e α*k.value x b / k.Z x b

/-- All numerical inputs are one-step comparisons at the native trit
depth of a single profile, including off-unit zeros. -/
structure Rule (k : Kernel) where
  Q : ℕ
  α : ℝ
  pos : 0 < Q
  ternary : 3 ∣ Q
  periodic : ∀ x b d, b ≤ 11 → k.value (x+Q*d) b = k.value x b
  paid : ∀ x b, x%3 ≠ 0 → b ≤ 11 → 0 < k.Z x b
  three : ∀ x b, x%3 ≠ 0 → b ≤ 11 →
    (∑ d ∈ range 3, k.fee α (x+Q*d) b ^ 16) ≤ 3

def Period (N : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ x b d, b ≤ 11 → f (x+N*d) b = f x b

theorem Period.mult {f : ℕ → ℕ → ℝ} {N : ℕ} (h : Period N f) (n : ℕ) :
    Period (N*n) f := by
  intro x b d hb
  rw [Nat.mul_assoc,h _ _ _ hb]

theorem indices_shift (x b m d : ℕ) : k.indices (x+3*m*d) b = k.indices x b := by
  ext j
  rw [indices,indices,mem_filter,mem_filter]
  unfold OK
  have ht : 2^(j+1)*(x+3*m*d)=2^(j+1)*x+3*(2^(j+1)*m*d) := by ring
  rw [ht,Nat.add_mul_mod_self_left]

theorem target_shift (m d : ℕ) (hi : i ∈ k.indices x b) :
    target (x+3*m*d) i = target x i+m*(2^(i+1)*d) := by
  have hi' : i ∈ k.indices (x+3*m*d) b := by rw [k.indices_shift];exact hi
  have h₁ := target_exact (mem_filter.mp hi).2.1
  have h₂ := target_exact (mem_filter.mp hi').2.1
  have h₃ : 2^(i+1)*(x+3*m*d)=2^(i+1)*x+3*(m*(2^(i+1)*d)) := by ring
  omega

theorem act_shift (x b m d : ℕ) (f : ℕ → ℕ → ℝ) :
    k.act (x+3*m*d) b f =
      ∑ i ∈ k.indices x b, k.weight i * f (target x i+m*(2^(i+1)*d)) (k.next b i) := by
  rw [act,k.indices_shift]
  exact sum_congr rfl fun _ hi => by rw [k.target_shift m d hi]

theorem act_period {m : ℕ} {f : ℕ → ℕ → ℝ} (h : Period m f) (x b d : ℕ) :
    k.act (x+3*m*d) b f = k.act x b f := by
  rw [k.act_shift,act]
  exact sum_congr rfl fun _ _ => by rw [h _ _ _ (k.next_le _ _)]

theorem spin {m : ℕ} {f : ℕ → ℕ → ℝ} (h : Period (3*m) f)
    (x b g : ℕ) (hb : b ≤ 11) :
    (∑ i ∈ range 3, f (x+m*(2^g*i)) b) = ∑ i ∈ range 3, f (x+m*i) b := by
  induction g with
  | zero => simp
  | succ n ih =>
    have he : f (x+m*(2^n*4)) b=f (x+m*(2^n*1)) b := by
      rw [show x+m*(2^n*4)=x+m*(2^n*1)+3*m*2^n by ring,h _ _ _ hb]
    refine Eq.trans ?_ ih
    rw [pow_succ]
    simp only [sum_range_succ,sum_range_zero,zero_add,mul_zero,add_zero,
      Nat.mul_assoc,show 2*2=(4:ℕ) by decide]
    rw [he]
    ring

theorem act_collect {m : ℕ} {f g : ℕ → ℕ → ℝ} (hp : Period (3*m) f)
    (h : ∀ x b, b ≤ 11 → (∑ d ∈ range 3, f (x+m*d) b) ≤ 3*g x b) (x b : ℕ) :
    (∑ d ∈ range 3, k.act (x+3*m*d) b f) ≤ 3*k.act x b g := by
  simp only [k.act_shift]
  rw [sum_comm,act,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sum,spin hp _ _ _ (k.next_le _ _),mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left (h _ _ (k.next_le _ _)) (k.weight_pos _).le

theorem empty {x : ℕ} (hx : x%3=0) (b : ℕ) : k.indices x b = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro i hi
  have ht := (mem_filter.mp hi).2.1
  rw [Nat.mul_mod,hx,mul_zero,Nat.zero_mod] at ht
  omega

theorem no_move {x : ℕ} (hx : x%3=0) (b : ℕ) (f : ℕ → ℕ → ℝ) :
    k.act x b f = 0 := by rw [act,k.empty hx,sum_empty]

namespace Rule
variable {k : Kernel} (p : Rule k)

def stride (j : ℕ) := p.Q*3^j
def s := 16*(p.α-k.κ)
def growth := e p.s

theorem growth_pos : 0 < p.growth := e_pos _

theorem stride_pos (j : ℕ) : 0 < p.stride j := Nat.mul_pos p.pos (by positivity)

theorem stride_succ (j : ℕ) : p.stride (j+1) = 3*p.stride j := by
  rw [stride,stride,pow_succ];ring

theorem period_value (n : ℕ) : Period (p.stride n) k.value :=
  Period.mult (show Period p.Q k.value from p.periodic) _

theorem period_Z (n : ℕ) : Period (p.stride (n+1)) k.Z := by
  rw [p.stride_succ]
  exact fun x b d _ => k.act_period (p.period_value n) x b d

theorem period_carry (n : ℕ) : Period (p.stride (n+1)) k.carry := by
  intro x b d hb
  rw [carry,carry,p.period_value (n+1) x b d hb,p.period_Z n x b d hb]

theorem period_fee (n : ℕ) : Period (p.stride (n+1)) (k.fee p.α) := by
  intro x b d hb
  rw [fee,fee,p.period_value (n+1) x b d hb,p.period_Z n x b d hb]

theorem period_val (n : ℕ) (z : ℝ) :
    Period (p.stride n) (fun x b => k.val n x b z) := by
  induction n generalizing z with
  | zero =>
    intro x b d hb
    simp only [val,p.period_value 0 x b d hb]
  | succ n ih =>
    intro x b d hb
    simp only [val,p.period_carry n x b d hb]
    rw [p.stride_succ,k.act_period (ih _) x b d]

theorem period_drop (n : ℕ) : Period (p.stride (n+1)) (k.drop n) := by
  have hp := (p.period_val n 1).mult 3
  rw [Nat.mul_comm (p.stride _),← p.stride_succ] at hp
  intro x b d hb
  unfold drop gain
  exact congrArg₂ (·-·) (hp x b d hb) (p.period_val (n+1) 1 x b d hb)

/-- The discounted seventeenth moment has the same inverse transfer
as the clipped value, with a single factor of growth per generation. -/
def energy (q : Rule k) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,x,b,z => k.value x b*(min z 1)^17
  | n+1,x,b,z => q.growth * (k.act x b (fun y l =>
      energy q n y l (k.carry x b * min z 1))/e k.κ)

def excess (n x b : ℕ) (z : ℝ) :=
  17*p.growth^(n+1)*(k.val n x b z-k.val (n+1) x b z)+p.energy (n+1) x b z

theorem period_energy (n : ℕ) (z : ℝ) :
    Period (p.stride n) (fun x b => p.energy n x b z) := by
  induction n generalizing z with
  | zero =>
    intro x b d hb
    simp only [energy,p.period_value 0 x b d hb]
  | succ n ih =>
    intro x b d hb
    simp only [energy,p.period_carry n x b d hb]
    rw [p.stride_succ,k.act_period (ih _) x b d]

theorem period_excess (n : ℕ) (z : ℝ) :
    Period (p.stride (n+1)) (fun x b => p.excess n x b z) := by
  have hp := (p.period_val n z).mult 3
  rw [Nat.mul_comm (p.stride _),← p.stride_succ] at hp
  intro x b d hb
  unfold excess
  have h₁ : k.val n (x+p.stride (n+1)*d) b z=k.val n x b z := hp x b d hb
  have h₂ : k.val (n+1) (x+p.stride (n+1)*d) b z=k.val (n+1) x b z :=
    p.period_val (n+1) z x b d hb
  have h₃ : p.energy (n+1) (x+p.stride (n+1)*d) b z=p.energy (n+1) x b z :=
    p.period_energy (n+1) z x b d hb
  simp only [h₁,h₂,h₃]

theorem energy_nn (n x : ℕ) (hb : b≤11) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ p.energy n x b z := by
  induction n generalizing x b z with
  | zero => exact mul_nonneg (k.value_nonneg x hb) (pow_nonneg (le_min hz zero_le_one) _)
  | succ n ih =>
    rw [energy]
    exact mul_nonneg p.growth_pos.le (div_nonneg (k.act_nonneg _ _ (fun y _ hl =>
      ih y hl (mul_nonneg (k.carry_nonneg x hb) (le_min hz zero_le_one)))) (e_pos _).le)

theorem fee_eq (x b : ℕ) : k.fee p.α x b ^16 = p.growth * k.carry x b ^16 := by
  have h : p.growth = (e p.α/e k.κ)^16 := by
    rw [growth,s,mul_comm,div_eq_mul_inv,← e_neg,← e_add]
    unfold e
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    push_cast
    rfl
  have he : k.fee p.α x b = e p.α / e k.κ * k.carry x b := by
    rw [fee,carry,← mul_div_assoc,← mul_assoc,div_mul_cancel₀ _ (e_pos k.κ).ne']
  rw [he,mul_pow,h]

theorem base (x : ℕ) (hb : b≤11) (z : ℝ) :
    p.excess 0 x b z ≤ k.fee p.α x b ^16 * p.energy 0 x b z := by
  by_cases hx : x%3=0
  · simp only [excess,val,energy,k.no_move hx,value,hx,ite_true,zero_mul,sub_zero,
      zero_div,mul_zero,add_zero,le_refl]
  have h₁ := p.paid x b hx hb
  have hh := e_pos k.κ
  have he : k.Z x b/e k.κ*k.carry x b = k.value x b := by
    unfold carry;field_simp
  have ht (u : ℝ) : 17*(u-min u 1)+(min u 1)^17 ≤ u^17 := by
    have hz := Bellman.record u 1 1 1 zero_le_one zero_le_one (by norm_num)
    simpa using hz
  have h := mul_le_mul_of_nonneg_left (ht (k.carry x b*min z 1))
    (mul_nonneg p.growth_pos.le (div_nonneg h₁.le hh.le))
  simp only [excess,val,energy,k.act_const]
  rw [p.fee_eq]
  rw [show k.value x b*min z 1=k.Z x b/e k.κ*k.carry x b*min z 1 by rw [he]]
  have he' : k.fee p.α x b ^16 * (k.value x b * min z 1 ^17) =
      p.growth * (k.Z x b/e k.κ) * (k.carry x b*min z 1)^17 := by
    rw [p.fee_eq,← he]; ring
  rw [p.fee_eq] at he'
  rw [he']
  exact (le_of_eq (by ring)).trans h

theorem excess_recur (n x b : ℕ) (z : ℝ) :
    p.excess (n+1) x b z = p.growth * (k.act x b (fun y l =>
      p.excess n y l (k.carry x b*min z 1))/e k.κ) := by
  rw [excess,val,val,energy]
  unfold act
  simp only [sum_div,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold excess
  rw [pow_succ _ (n+1)]
  ring

theorem one_lift (n x : ℕ) (hb : b ≤ 11) {z : ℝ} (hz : 0 ≤ z) :
    (∑ d ∈ range 3, p.excess n (x+p.stride n*d) b z) ≤ 3*p.energy n x b z := by
  induction n generalizing x b z with
  | zero =>
    have h : (∑ d ∈ range 3, k.fee p.α (x+p.stride 0*d) b ^16) ≤ 3 := by
      by_cases hx : x%3=0
      · have ht (d : ℕ) : k.value (x+p.stride 0*d) b=0 := by
          rw [p.period_value 0 x b d hb,value,ite_eq_left hx]
        simp [fee,ht]
      · simpa only [stride,pow_zero,mul_one] using p.three x b hx hb
    refine (sum_le_sum (fun d _ => p.base (x+p.stride 0*d) hb z)).trans ?_
    have ht (d : ℕ) : p.energy 0 (x+p.stride 0*d) b z=p.energy 0 x b z :=
      p.period_energy 0 z x b d hb
    simp only [ht,← sum_mul]
    exact mul_le_mul_of_nonneg_right h (p.energy_nn _ _ hb hz)
  | succ n ih =>
    simp only [p.excess_recur,p.period_carry n x b _ hb]
    rw [← mul_sum,← sum_div,p.stride_succ]
    conv_rhs => rw [energy]
    let t := k.carry x b*min z 1
    have ht : 0 ≤ t := mul_nonneg (k.carry_nonneg _ hb) (le_min hz zero_le_one)
    have hh := p.period_excess n t
    rw [p.stride_succ] at hh
    have H := k.act_collect (g:=fun y l => p.energy n y l t) hh
      (fun y l hl => ih y hl ht) x b
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H (e_pos k.κ).le)
      p.growth_pos.le).trans_eq ?_
    unfold t
    ring

#print axioms period_drop
#print axioms base
#print axioms one_lift

end Rule
end Kernel

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
