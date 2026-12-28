module
public import D37OriginReset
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

namespace Secondary

/-! Twelve predecessor inequalities certify every possible adaptive
increment date. No discretization of heights or histories is used. -/
def coeff : ℕ → ℕ × ℕ
  | 0 => (2904490000,0)
  | 1 => (3103089806,6092047947833)
  | 2 => (3323889212,14746769518340)
  | 3 => (3570721332,26443341709604)
  | 4 => (3848355397,41778124829918)
  | 5 => (4162800285,61502736962403)
  | 6 => (4521736194,86578018651719)
  | 7 => (4935138720,118252188408409)
  | 8 => (5416205449,158176864858998)
  | 9 => (5982771626,208584248901534)
  | 10 => (6659543450,272566694830087)
  | 11 => (7481759484,354535056980792)
  | _ => (8501472456,461005092811567)

def a (i : Fin 13) := (coeff i.val).1
def b (i : Fin 13) := (coeff i.val).2
def prev (i : Fin 13) : Fin 13 := ⟨i.val - 1,by omega⟩
def delta (i : Fin 13) := a i - 2635964375
def ratio (i : Fin 13) := 17*79485744000+16*delta i
def M : ℕ := 107633

theorem certified : ∀ i : Fin 13, 2904490000 ≤ a i ∧
    a i*M ≤ b i + 357508*1270000000 ∧
    (i ≠ 0 →
    (16*79485744000)*a i ≤ ratio i*a (prev i) ∧
    ratio i*b (prev i) + 16*delta i*766490799376000 + 20*79485744000*1270000000000
        ≤ (16*79485744000)*b i) := by decide +kernel

def c : ℝ := 55/1000
def κ : ℝ := 2287/10^6
def α : ℝ := 7524/10^6
def g : ℝ := 12/127-55/1000
def D : ℝ := 12/127*14233-740
def line (m : ℕ) (i : Fin 13) := ((a i:ℝ)*m-b i)/1270000000000

def peak (m : ℕ) : Fin 13 :=
  Classical.choose (exists_max_image univ (line m) univ_nonempty)

def β (m : ℕ) := line m (peak m)

theorem below (m : ℕ) (i : Fin 13) : line m i ≤ β m :=
  (Classical.choose_spec (exists_max_image univ (line m) univ_nonempty)).2 i (mem_univ _)

theorem initial (m : ℕ) : line m 0 = κ*m := by
  rw [line,show a 0=2904490000 from rfl,show b 0=0 from rfl]
  norm_num [κ]
  ring

theorem floor (m : ℕ) : κ*m ≤ β m := (initial m).symm.trans_le (below m _)

theorem zero : β 0 = 0 := by
  have h₁ := floor 0
  have h₂ : β 0 ≤ 0 := by
    simp only [β,line,Nat.cast_zero,mul_zero,zero_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  norm_num at h₁
  exact le_antisymm h₂ h₁

theorem slope {u v : ℕ} (hu : u ≤ v) : β u - κ*u ≤ β v - κ*v := by
  let i := peak u
  have h : (2904490000:ℝ) ≤ a i := by exact_mod_cast (certified i).1
  have hv : (u:ℝ) ≤ v := by exact_mod_cast hu
  have ht := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)
  have he := below v i
  change line u i - κ*u ≤ _
  unfold line at he ⊢
  unfold κ
  linarith only [he,ht]

theorem nondecreasing : Monotone β := by
  intro u v hu
  have h := slope hu
  have hv : (u:ℝ) ≤ v := by exact_mod_cast hu
  unfold κ at h
  linarith only [h,hv]

theorem last : 357507/1000 ≤ β M ∧ β M ≤ 357508/1000 := by
  constructor
  · refine le_trans ?_ (below M 12)
    rw [line,show a 12=8501472456 from rfl,show b 12=461005092811567 from rfl]
    norm_num [M]
  · have hu : (a (peak M):ℝ) * M ≤ b (peak M) + 357508*1270000000 := by
      exact_mod_cast (certified (peak M)).2.1
    unfold β line
    linarith only [hu]

theorem discard {x : ℝ} (h : β M + g*x ≤ D) : 55/1000*x + 13 ≤ β M := by
  unfold g D at h
  linarith only [h,last.1]

theorem handoff {m : ℕ} {x : ℝ} (hm : m ≤ M) (h : D ≤ β m + g*x) :
    6263 ≤ x := by
  unfold g D at h
  linarith only [h,last.2,nondecreasing hm]

private theorem algebra {a b c d m h y : ℝ}
    (h₁ : (16*79485744000)*a*m ≤ (17*79485744000+16*(a-2635964375))*c*m)
    (h₂ : (17*79485744000+16*(a-2635964375))*((c*m-d)/1270000000000) ≤
      (17*79485744000+16*(a-2635964375))*y)
    (h₃ : (a-2635964375)*(y+g*(1.58496*(21+h))) ≤ (a-2635964375)*D)
    (hv : (17*79485744000+16*(a-2635964375))*d + 16*(a-2635964375)*766490799376000 +
      20*79485744000*1270000000000 ≤ 16*79485744000*b) :
    16*((a*(m+h)-b)/1270000000000)-17*y-16*α*h ≤ -(1.585*55/1000)*h-20 := by
  unfold g D at h₃
  unfold α
  linarith only [hv,h₁,h₂,h₃]

private theorem delta_eq {n : ℕ} (h : 2635964375 ≤ n) :
    ((n-2635964375:ℕ):ℝ) = (n:ℝ)-2635964375 := by
  exact (Nat.cast_sub (R:=ℝ) h).trans (congrArg ((n:ℝ) - ·) (by norm_num))

private theorem certified_step {m h : ℕ} (i : Fin 13) (hi : i ≠ 0)
    (hh : β m + g * (1.58496*(21+(h:ℝ))) ≤ D) :
    16*line (m+h) i - 17*β m - 16*α*h ≤ -(1.585*55/1000)*h-20 := by
  obtain ⟨ha,_,hj⟩ := certified i
  obtain ⟨hr,hb⟩ := hj hi
  have hu : 2635964375 ≤ a i := le_trans (by decide : 2635964375 ≤ 2904490000) ha
  have ht : (16*79485744000:ℝ)*a i ≤ (ratio i:ℝ)*a (prev i) := by exact_mod_cast hr
  have hv : (ratio i:ℝ)*b (prev i) + 16*(delta i:ℝ)*766490799376000 +
      20*79485744000*1270000000000 ≤ (16*79485744000:ℝ)*b i := by exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) m)
  have h₂ := mul_le_mul_of_nonneg_left (below m (prev i)) (Nat.cast_nonneg (α:=ℝ) (ratio i))
  have h₃ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (delta i))
  have hδ : (delta i:ℝ)=(a i:ℝ)-2635964375 := delta_eq hu
  have hR : (ratio i:ℝ)=17*79485744000+16*((a i:ℝ)-2635964375) := by
    unfold ratio
    push_cast
    rw [hδ]
    norm_num
  rw [hR,hδ] at hv
  rw [hR] at h₁ h₂
  rw [hδ] at h₃
  rw [line,Nat.cast_add]
  exact algebra h₁ h₂ h₃ hv

/-- Either the full prefix retains the original cap, or the step admits
a twenty-bit pointwise loss bound before summing over physical sites. -/
theorem split {m h : ℕ} (hh : β m + g * (1.58496*(21+(h:ℝ))) ≤ D) :
    (∀ j, j ≤ m+h → β j = κ*j) ∨
    16*β (m+h) - 17*β m - 16*α*h ≤ -(1.585*55/1000)*h-20 := by
  by_cases hi : peak (m+h) = 0
  · left
    intro j hj
    have h₁ : β (m+h) = κ*((m+h:ℕ):ℝ) := by rw [β,hi,initial]
    exact le_antisymm (by linarith only [slope hj,h₁]) (floor j)
  · exact Or.inr (certified_step _ hi hh)

theorem calendar :
    M+1+19225+4904=131763 ∧
    100000000*23399+41503751*(131763+7412) ≤ 100000000*91326+50000000 ∧
    91717+3*(131763+7412)+4 ≤ 2^19 ∧
    241*(14233-6263+7) ≤ 100*19225 := by decide


variable {T : ℕ → ℕ}

def engine (hc : Profile.Checked Profile.second T) : Kernel where
  a := 189/200
  κ := κ
  credit := false
  V x _ := Profile.profile Profile.second (189/200) T x
  ap := by norm_num
  cap _ _ h _ :=
    ⟨Profile.profile_pos Profile.secondRate hc h,Profile.profile_upper Profile.secondRate hc _⟩

def process (hc : Profile.Checked Profile.second T) : (engine hc).Rule :=
  Kernel.unrestricted hc Profile.secondRate rfl rfl (fun _ _ => rfl)

theorem table_period (hc : Profile.Checked Profile.second T) :
    (process hc).Q = 3^20 := rfl

theorem y_rate : 1.038 ≤ e c ∧ e c ≤ 1.04 := by
  unfold e c
  constructor
  · apply power_bottom 11 200 <;> norm_num
  · apply power_top 11 200 <;> norm_num

theorem mean (hc : Profile.Checked Profile.second T) (ht : Profile.HasTotal Profile.second T) :
    0.000900 ≤ (process hc).μ 0 := by
  have h := Profile.weighted_total hc (by decide) ht (189/200)
  rw [show -(189/200:ℝ) = c-1 by norm_num [c],
    Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one] at h
  let f := Profile.profile Profile.second (189/200) T
  change (3152037862702040:ℝ) * (1+e c/2) ≤
    (∑ x ∈ range (3*Profile.second.n), f x) * (1525743616:ℝ) at h
  have he (x : ℕ) : (engine hc).value x 0 = f x :=
    Kernel.unrestricted_value (k:=engine hc) (c:=Profile.second) (s:=189/200)
      (U:=T) (fun _ _ => rfl) _ _
  rw [Kernel.Rule.μ,Kernel.avg]
  simp only [he]
  change 0.000900 ≤ (∑ x ∈ range (3*Profile.second.n), f x)/3486784401
  linarith only [h,y_rate.1]

#print axioms mean
#print axioms split
#print axioms calendar
#print axioms discard
#print axioms handoff
end Secondary

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
