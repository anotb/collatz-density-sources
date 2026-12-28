module
public import D37OriginAverage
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

namespace Kernel.Rule
variable {k : Kernel} (p : Rule k) {b x : ℕ}

def tail (n x b : ℕ) : ℝ :=
  ∑ i ∈ range n, p.moment (i+1) x b / p.growth^(i+1)

theorem tail_nn (n x : ℕ) (hb : b≤11) : 0 ≤ p.tail n x b :=
  sum_nonneg fun _ _ => div_nonneg (p.moment_nn _ x hb) (pow_nonneg p.growth_pos.le _)

theorem charge_one (j x b : ℕ) :
    p.moment (j+1) x b / p.growth^(j+1) =
      k.carry x b^16/k.Z x b * (k.act x b (fun y l => k.value y l*p.moment j y l)/p.growth^j) := by
  rw [moment,p.fee_eq,pow_succ]
  have hp := p.growth_pos
  simp only [div_eq_mul_inv]
  field_simp
  rw [pow_succ _ j]
  ring

theorem tail_step (n x b : ℕ) :
    p.tail (n+1) x b =
      k.carry x b^16/k.Z x b * k.act x b (fun y l => k.value y l*(1+p.tail n y l)) := by
  rw [tail]
  simp only [p.charge_one,← mul_sum]
  congr 1
  unfold act
  simp only [sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ',moment,pow_zero,div_one,mul_one,add_comm]
  simp only [tail,mul_add,mul_sum,mul_one,mul_div_assoc]

theorem difference {ρ R z : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    max 0 (1-ρ/R*min (R*min z 1) 1) ≤
      max 0 (1-ρ*min z 1) + 1/(44*(ρ/R)^16) := by
  have hp := div_pos hρ hR
  have h₁ : 0 ≤ max 0 (1-ρ*min z 1) := le_max_left _ _
  have h₂ : 0 ≤ 1/(44*(ρ/R)^16) := by positivity
  refine max_le (add_nonneg h₁ h₂) ?_
  rcases le_total (R*min z 1) 1 with h|h
  · rw [min_eq_left h,← mul_assoc,div_mul_cancel₀ _ hR.ne']
    exact (le_max_right _ _).trans (le_add_of_nonneg_right h₂)
  · rw [min_eq_right h,mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left h₁)
    rw [le_div_iff₀ (by positivity)]
    linarith only [Clipped.hinge _ hp.le]

private theorem transport {V L d A U ρ D : ℝ}
    (hv : 0<V) (hl : 0<L) (hd : 0<d) (hr : 0<ρ)
    (h : L*(1-D) ≤ ρ/(d*V/L)*A + U/(44*(ρ/(d*V/L))^16)) :
    V*(1-D) ≤ ρ*(A/d) + V*((d*V/L)^16/L*U)/(44*ρ^16) := by
  have h₁ := mul_le_mul_of_nonneg_left h (div_nonneg hv.le hl.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hl.ne'] at h₁
  refine h₁.trans_eq ?_
  rw [mul_add]
  congr 1
  · field_simp
  · rw [div_pow,div_pow]
    field_simp

/-- Induct on the physical continuation itself, with the residual cap.
This avoids a separate prefix-law witness at the switch. -/
theorem potential_charge (n x : ℕ) (hb : b ≤ 11)
    (z : ℝ) {ρ : ℝ} (hr : 0 < ρ) :
    k.value x b*(1-max 0 (1-ρ*min z 1)) ≤
        ρ*k.val n x b z + k.value x b*p.tail n x b/(44*ρ^16) := by
  induction n generalizing x b ρ z with
  | zero =>
    rw [val,tail,sum_range_zero,mul_zero,zero_div,add_zero,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [le_max_right 0 (1-ρ*min z 1)])
      (k.value_nonneg _ hb)
  | succ n ih =>
    by_cases hx : x%3=0
    · rw [k.val_zero _ hx,value,ite_eq_left hx]
      simp
    have hv : 0<k.value x b := by rw [value,ite_eq_right hx];exact (k.cap _ _ hx hb).1
    have hl := p.paid x b hx hb
    have hd := e_pos k.κ
    have hR : 0 < k.carry x b := div_pos (mul_pos hd hv) hl
    let R := k.carry x b
    let A := fun y l => k.val n y l (R*min z 1)
    let D := max 0 (1-ρ*min z 1)
    let U := fun y l => k.value y l * (1+p.tail n y l)
    have h (y l : ℕ) (hl' : l≤11) :
        k.value y l*(1-D) ≤ ρ/R*A y l + U y l/(44*(ρ/R)^16) := by
      have h₀ := ih y hl' (R*min z 1) (div_pos hr hR)
      have h₁ := mul_le_mul_of_nonneg_left
        (difference (z:=z) hr hR) (k.value_nonneg y hl')
      unfold D A U R
      unfold R at h₀
      simp only [div_eq_mul_inv] at h₀ h₁ ⊢
      linarith only [h₀,h₁]
    have h₂ := k.act_mono (x:=x) (b:=b) h
    rw [k.act_const] at h₂
    have h₃ : k.Z x b*(1-D) ≤ ρ/R*k.act x b A + k.act x b U/(44*(ρ/R)^16) := by
      refine h₂.trans_eq ?_
      rw [act,act,act,mul_sum,sum_div,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [val,p.tail_step]
    exact transport hv hl hd hr h₃

theorem hinge (n : ℕ) (hx : x%3 ≠ 0) (hb : b ≤ 11) {ρ : ℝ} (hr : 1 ≤ ρ) :
    max 0 (1-ρ*k.gain n x b/k.value x b) ≤ p.tail n x b/(44*ρ^16) := by
  have hp := lt_of_lt_of_le zero_lt_one hr
  have hv : 0 < k.value x b := by rw [value,ite_eq_right hx];exact (k.cap _ _ hx hb).1
  have h := p.potential_charge n x hb 1 hp
  rw [min_self,mul_one,max_eq_left (sub_nonpos.mpr hr),sub_zero,mul_one] at h
  refine max_le (div_nonneg (p.tail_nn _ _ hb) (by positivity)) ?_
  rw [← div_self hv.ne',← sub_div,div_le_iff₀ hv,gain]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

#print axioms tail_step
#print axioms potential_charge
#print axioms hinge

end Kernel.Rule

namespace Kernel
variable {k : Kernel} {c : Profile.Config} {U : ℕ → ℕ} {w : ℕ → ℕ → ℕ} {s α : ℝ}

theorem unrestricted_value
    (h : ∀ x j, k.V x j = Profile.profile c s U x) (x b : ℕ) :
    k.value x b = Profile.profile c s U x := by
  unfold value
  split
  · rename_i hx
    simp [Profile.profile,Profile.v,hx]
  · exact h _ _

theorem unrestricted_Z (hu : k.credit = false) (ha : k.a=s)
    (h : ∀ x j, k.V x j = Profile.profile c s U x) (x b : ℕ) :
    k.Z x b = Profile.transfer s (Profile.profile c s U) x := by
  rw [Z,act,indices,sum_filter]
  simp only [width,hu,Bool.false_eq_true,ite_false,weight,ha,
    unrestricted_value h,Profile.transfer,Profile.term,OK,false_implies,and_true]
  rfl

def unrestricted (hc : Profile.Checked c U) (hr : Profile.Rate c s α)
    (hu : k.credit=false) (ha : k.a=s) (h : ∀ x j, k.V x j=Profile.profile c s U x) :
    Rule k := by
  have hp (x d : ℕ) : Profile.profile c s U (x+3*c.n*d)=Profile.profile c s U x := by
    by_cases hx : x%3=0
    · have hd : (x+3*c.n*d)%3=0 := by rw [Nat.mul_assoc];omega
      simp [Profile.profile, Profile.v, hd,hx]
    · exact Profile.lift_profile hc hx d
  refine ⟨3*c.n,α,Nat.mul_pos (by decide) hc.npos,dvd_mul_right _ _,?_,?_,?_⟩
  · intro x b d _
    rw [unrestricted_value h,unrestricted_value h,hp]
  · intro x b hx _
    rw [unrestricted_Z hu ha h]
    exact (Profile.point hc hr hx).1
  · intro x b hx _
    simp only [fee,unrestricted_value h,unrestricted_Z hu ha h,hp]
    exact Profile.moment hr hc hx

theorem credit_value (h : k.V = Profile.Credit.V w) (x b : ℕ) :
    k.value x b = Profile.Credit.V w x b := by
  unfold value
  split
  · rename_i hx
    simp [Profile.Credit.V,Profile.Credit.value,hx]
  · rw [h]

theorem credit_Z (hu : k.credit=true) (ha : k.a=Profile.Credit.p)
    (h : k.V = Profile.Credit.V w) (x b : ℕ) :
    k.Z x b = Profile.Credit.L w x b := by
  rw [Z,act,indices,sum_filter]
  simp only [width,hu,ite_true,weight,ha,credit_value h,Profile.Credit.L,
    Profile.Credit.ok,OK,true_implies,Bool.and_eq_true,decide_eq_true_eq,next]
  rfl

def labelled (hw : Profile.Credit.Rows w) (hu : k.credit=true) (ha : k.a=Profile.Credit.p)
    (h : k.V=Profile.Credit.V w) : Rule k := by
  refine ⟨3*Profile.Credit.n,Profile.Credit.a,by decide,dvd_mul_right _ _,?_,?_,?_⟩
  · intro x b d _
    rw [credit_value h,credit_value h,Profile.Credit.shift_self]
  · intro x b hx hb
    rw [credit_Z hu ha h]
    exact (Profile.Credit.individual hw hx hb).1
  · intro x b hx hb
    simp only [fee,credit_value h,credit_Z hu ha h,Profile.Credit.shift_self]
    exact Profile.Credit.moment hw hx hb

end Kernel

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

def a₀ : (t.policy 1).Rule :=
  Kernel.unrestricted t.primary Profile.primaryRate rfl
    (by change 1-c₀=(19:ℝ)/20;norm_num [c₀]) (fun _ _ => rfl)
def a₁ : (t.policy 44346).Rule :=
  Kernel.unrestricted t.next Profile.secondRate rfl
    (by change 1-first.c=(189:ℝ)/200;norm_num [first]) (fun _ _ => rfl)
def a₂ : (t.policy 74727).Rule :=
  Kernel.unrestricted t.late Profile.thirdRate rfl
    (by change 1-second.c=(469:ℝ)/500;norm_num [second]) (fun _ _ => rfl)
def a₃ : (t.policy 99308).Rule :=
  Kernel.labelled t.credit rfl
    (by change 1-third.c=Profile.Credit.p;norm_num [third,Profile.Credit.p]) rfl

theorem slopes :
    t.a₀.s=lateSlope ∧ t.a₁.s=first.slope ∧ t.a₂.s=second.slope ∧ t.a₃.s=third.slope := by
  refine ⟨rfl,?_,?_,?_⟩
  · change 16*((7524:ℝ)/10^6-first.κ)=first.slope
    norm_num [Row.slope,first]
  · change 16*((977:ℝ)/10^5-second.κ)=second.slope
    norm_num [Row.slope,second]
  · change 16*(Profile.Credit.a-third.κ)=third.slope
    norm_num [Row.slope,third,Profile.Credit.a]

theorem depths :
    t.a₀.Q=3^21 ∧ t.a₁.Q=3^20 ∧ t.a₂.Q=3^19 ∧ t.a₃.Q=3^18 :=
  ⟨rfl,rfl,rfl,rfl⟩

end Tables

#print axioms Kernel.unrestricted
#print axioms Kernel.labelled
#print axioms Tables.slopes
#print axioms Tables.depths

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
