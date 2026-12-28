module
public import D37OriginLift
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

theorem blocks (N r : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (N*r), f x) = ∑ x ∈ range N, ∑ d ∈ range r, f (x+N*d) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ (n:=r),sum_add_distrib]
    exact congrArg₂ (·+·) rfl (sum_congr rfl fun i _ => by rw [Nat.add_comm i])

def avg (N : ℕ) (f : ℕ → ℝ) : ℝ := (∑ x ∈ range N, f x)/N

theorem avg_of_three {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ x, (∑ d ∈ range 3, f (x+N*d)) ≤ 3*g x) :
    avg (3*N) f ≤ avg N g := by
  rw [avg,avg,Nat.mul_comm 3,blocks,Nat.cast_mul,Nat.cast_ofNat]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)).trans_eq ?_
  rw [← mul_sum,mul_comm (N:ℝ),mul_div_mul_left _ _ (by norm_num : (3:ℝ) ≠ 0)]

theorem avg_replicate {N : ℕ} {f : ℕ → ℝ} (m : ℕ) (hm : 0 < m)
    (h : ∀ x d, f (x+N*d) = f x) : avg (N*m) f = avg N f := by
  rw [avg,avg,blocks,Nat.cast_mul]
  simp only [h,sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [mul_comm (N:ℝ),mul_div_mul_left _ _ hp.ne']

theorem real_mean (b : ℕ) (f : ℕ → ℝ) :
    Ray.normalizedMean b f = avg (3^b) f := by
  rw [Ray.normalizedMean,avg,← sum_div,Nat.cast_pow,Nat.cast_ofNat]

theorem spatial {N : ℕ} {f : ℕ → ℝ} (m : ℕ) (_hm : 0 < m)
    (h : ∀ x d, f (x+N*d)=f x) (x : ℕ) : f (x%(N*m))=f x := by
  have he := h (x%(N*m)) (m*(x/(N*m)))
  rw [← Nat.mul_assoc,Nat.mod_add_div] at he
  exact he.symm

theorem avg_nonneg {f : ℕ → ℝ} {N : ℕ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg N f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem avg_at_most_one {f : ℕ → ℝ} {N : ℕ} (hn : 0<N) (h : ∀ x, f x ≤ 1) :
    avg N f ≤ 1 := by
  rw [avg,div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<N)]
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun x _ => h x)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,one_mul]

namespace Rule

variable {k : Kernel} (p : Rule k) {b : ℕ}

def μ (b : ℕ) := avg p.Q (fun x => k.value x b)
def δ (n b : ℕ) := avg (p.stride (n+1)) (fun x => k.drop n x b)
def remainder (n b : ℕ) := avg (p.stride n) (fun x => p.energy n x b 1)

theorem δ_nn (n : ℕ) (hb : b≤11) : 0 ≤ p.δ n b :=
  avg_nonneg fun x => (k.drop_bounds n x hb).1

theorem μ_cap (hb : b≤11) : p.μ b ≤ 1 := avg_at_most_one p.pos (fun x => k.value_le x hb)

theorem step_price (n : ℕ) (hb : b≤11) :
    17*p.growth^(n+1)*p.δ n b + p.remainder (n+1) b ≤ p.remainder n b := by
  have h := avg_of_three (N:=p.stride n)
    (f:=fun x => p.excess n x b 1) (g:=fun x => p.energy n x b 1)
    (fun x => p.one_lift n x hb zero_le_one)
  rw [← p.stride_succ] at h
  refine le_trans (le_of_eq ?_) h
  unfold δ remainder avg excess drop gain
  rw [sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem record_bound (n : ℕ) (hb : b≤11) :
    ∑ j ∈ range n, e (p.s*(j+1:ℕ))*p.δ j b ≤ p.μ b/17 := by
  have h : 17*(∑ j ∈ range n, e (p.s*(j+1:ℕ))*p.δ j b)+p.remainder n b ≤ p.μ b := by
    induction n with
    | zero =>
      simp only [sum_range_zero,mul_zero,zero_add,remainder,stride,energy,min_self,
        one_pow,mul_one,μ,avg,pow_zero]
      exact le_rfl
    | succ n ih =>
      have h₁ := p.step_price n hb
      have h₂ : e (p.s*(n+1:ℕ))=p.growth^(n+1) :=
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) p.s (n+1)
      rw [sum_range_succ,h₂]
      linarith only [ih,h₁]
  have hz : 0 ≤ p.remainder n b := avg_nonneg fun x =>
    p.energy_nn n x hb zero_le_one
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<17)]
  linarith only [h,hz]

/-- Unweighted path energy. The local root comparison uses only this
quantity and the physical site, with no conditioning on success. -/
def moment (q : Rule k) : ℕ → ℕ → ℕ → ℝ
  | 0,_,_ => 1
  | n+1,x,b => k.fee q.α x b^16/k.Z x b *
      k.act x b (fun y l => k.value y l*moment q n y l)

theorem moment_nn (n x : ℕ) (hb : b≤11) : 0 ≤ p.moment n x b := by
  induction n generalizing x b with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [moment]
    exact mul_nonneg
      (div_nonneg (Even.pow_nonneg (by decide : Even 16) _) (k.Z_nonneg _ _))
      (k.act_nonneg _ _ (fun y _ hl => mul_nonneg (k.value_nonneg _ hl) (ih y hl)))

theorem period_moment (n : ℕ) : Period (p.stride n) (p.moment n) := by
  induction n with
  | zero => exact fun _ _ _ _ => rfl
  | succ n ih =>
    intro x b d hb
    have hp : Period (p.stride n) (fun y l => k.value y l*p.moment n y l) := by
      intro y l m hl
      exact congrArg₂ (·*·) (p.period_value n y l m hl) (ih y l m hl)
    rw [moment,moment,p.period_fee n x b d hb,p.period_Z n x b d hb,p.stride_succ,
      k.act_period hp]

theorem one_moment (n x : ℕ) (hb : b≤11) :
    (∑ d ∈ range 3, p.moment (n+1) (x+p.stride n*d) b) ≤ 3*p.moment n x b := by
  induction n generalizing x b with
  | zero =>
    by_cases hu : x%3=0
    · have hz (d : ℕ) : k.value (x+p.stride 0*d) b=0 := by
        rw [p.period_value _ x b d hb,value,ite_eq_left hu]
      simp [moment,fee,hz]
    · rw [moment,mul_one]
      refine le_trans ?_ (show (∑ d ∈ range 3, k.fee p.α (x+p.stride 0*d) b ^16) ≤ 3 by
        simpa only [stride,pow_zero,mul_one] using p.three x b hu hb)
      apply sum_le_sum
      intro d _
      rw [moment]
      have hx : (x+p.stride 0*d)%3≠0 := by
        have h : 3 ∣ p.stride 0*d := dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left p.ternary _) _
        rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd h,add_zero,Nat.mod_mod]
      simp only [moment,mul_one]
      exact le_of_eq (div_mul_cancel₀ _ (p.paid _ _ hx hb).ne')
  | succ n ih =>
    let f := fun y l => k.value y l*p.moment (n+1) y l
    let g := fun y l => k.value y l*p.moment n y l
    have hp : Period (p.stride (n+1)) f := by
      intro y l d hl
      unfold f
      rw [p.period_value _ _ _ _ hl,p.period_moment _ _ _ _ hl]
    have hi : ∀ y l, l≤11 →
        (∑ d ∈ range 3, f (y+p.stride n*d) l) ≤ 3*g y l := by
      intro y l hl
      unfold f g
      simp only [p.period_value n y l _ hl,← mul_sum]
      rw [mul_left_comm 3]
      exact mul_le_mul_of_nonneg_left (ih y hl) (k.value_nonneg y hl)
    rw [p.stride_succ] at hp
    have hh := k.act_collect hp hi x b
    have hs : 0 ≤ k.fee p.α x b^16/k.Z x b :=
      div_nonneg (Even.pow_nonneg (by decide : Even 16) _) (k.Z_nonneg _ _)
    conv_lhs =>
      arg 2
      ext d
      rw [moment,p.period_fee n x b d hb,p.period_Z n x b d hb,p.stride_succ]
    rw [← mul_sum,moment,mul_left_comm 3]
    exact mul_le_mul_of_nonneg_left hh hs

theorem average_moment (n : ℕ) (hb : b ≤ 11) :
    avg (p.stride n) (fun x => p.moment n x b) ≤ 1 := by
  induction n with
  | zero => exact avg_at_most_one (p.stride_pos _) fun _ => le_rfl
  | succ n ih =>
    rw [p.stride_succ]
    exact (avg_of_three (f:=fun x => p.moment (n+1) x b) (g:=fun x => p.moment n x b)
      (fun x => p.one_moment n x hb)).trans ih

#print axioms record_bound
#print axioms period_moment
#print axioms average_moment

end Rule
end Kernel

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
