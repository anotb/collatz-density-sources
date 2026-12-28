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

namespace Relay

/-! Fifteen predecessor inequalities certify every possible adaptive
increment date. No discretization of heights or histories is used. -/
def coeff : ℕ → ℕ × ℕ
  | 0 => (2122297000,0)
  | 1 => (2262990267,4340434948526)
  | 2 => (2416899789,10439314075483)
  | 3 => (2585836459,18578791475185)
  | 4 => (2771955848,29095285734890)
  | 5 => (2977844565,42393033941093)
  | 6 => (3206633795,58961928041491)
  | 7 => (3462150683,79401299778363)
  | 8 => (3749122931,104452102664592)
  | 9 => (4073460611,135041171543990)
  | 10 => (4442650500,172343197285992)
  | 11 => (4866319833,217869284224619)
  | 12 => (5357059644,273596407051583)
  | 13 => (5931661365,342161659940615)
  | 14 => (6613027922,427162563293307)
  | _ => (7433232403,533637744546481)

def a (i : Fin 16) := (coeff i.val).1
def b (i : Fin 16) := (coeff i.val).2
def prev (i : Fin 16) : Fin 16 := ⟨i.val - 1,by omega⟩
def delta (i : Fin 16) := a i - 1923332450
def ratio (i : Fin 16) := 17*89550240000+16*delta i
def M : ℕ := 133579

theorem certified : ∀ i : Fin 16, 2122297000 ≤ a i ∧
    a i*M ≤ b i + 361643*1270000000 ∧
    (i ≠ 0 →
    (16*89550240000)*a i ≤ ratio i*a (prev i) ∧
    ratio i*b (prev i) + 16*delta i*851369444960000 + 14*89550240000*1270000000000
        ≤ (16*89550240000)*b i) := by decide +kernel

def κ : ℝ := 167110/10^8
def α : ℝ := 646756/10^8
def g : ℝ := 12/127-1/20
def D : ℝ := 12/127*14233-673
def line (m : ℕ) (i : Fin 16) := ((a i:ℝ)*m-b i)/1270000000000

def peak (m : ℕ) : Fin 16 :=
  Classical.choose (exists_max_image univ (line m) univ_nonempty)

def β (m : ℕ) := line m (peak m)

theorem below (m : ℕ) (i : Fin 16) : line m i ≤ β m :=
  (Classical.choose_spec (exists_max_image univ (line m) univ_nonempty)).2 i (mem_univ _)

theorem initial (m : ℕ) : line m 0 = κ*m := by
  rw [line,show a 0=2122297000 from rfl,show b 0=0 from rfl]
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
  have h : (2122297000:ℝ) ≤ a i := by exact_mod_cast (certified i).1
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

theorem last : 361642/1000 ≤ β M ∧ β M ≤ 361643/1000 := by
  constructor
  · refine le_trans ?_ (below M 15)
    rw [line,show a 15=7433232403 from rfl,show b 15=533637744546481 from rfl]
    norm_num [M]
  · have hu : (a (peak M):ℝ) * M ≤ b (peak M) + 361643*1270000000 := by
      exact_mod_cast (certified (peak M)).2.1
    unfold β line
    linarith only [hu]

theorem discard {x : ℝ} (h : β M + g*x ≤ D) : x/20 + 13 ≤ β M := by
  unfold g D at h
  linarith only [h,last.1]

theorem handoff {m : ℕ} {x : ℝ} (hm : m ≤ M) (h : D ≤ β m + g*x) :
    6972 ≤ x := by
  unfold g D at h
  linarith only [h,last.2,nondecreasing hm]

private theorem algebra {a b c d m h y : ℝ}
    (h₁ : (16*89550240000)*a*m ≤ (17*89550240000+16*(a-1923332450))*c*m)
    (h₂ : (17*89550240000+16*(a-1923332450))*((c*m-d)/1270000000000) ≤
      (17*89550240000+16*(a-1923332450))*y)
    (h₃ : (a-1923332450)*(y+g*(1.58496*(21+h))) ≤ (a-1923332450)*D)
    (hv : (17*89550240000+16*(a-1923332450))*d + 16*(a-1923332450)*851369444960000 +
      14*89550240000*1270000000000 ≤ 16*89550240000*b) :
    16*((a*(m+h)-b)/1270000000000)-17*y-16*α*h ≤ -(1.585/20)*h-14 := by
  unfold g D at h₃
  unfold α
  linarith only [hv,h₁,h₂,h₃]

private theorem delta_eq {n : ℕ} (h : 1923332450 ≤ n) :
    ((n-1923332450:ℕ):ℝ) = (n:ℝ)-1923332450 := by
  exact (Nat.cast_sub (R:=ℝ) h).trans (congrArg ((n:ℝ) - ·) (by norm_num))

private theorem certified_step {m h : ℕ} (i : Fin 16) (hi : i ≠ 0)
    (hh : β m + g * (1.58496*(21+(h:ℝ))) ≤ D) :
    16*line (m+h) i - 17*β m - 16*α*h ≤ -(1.585/20)*h-14 := by
  obtain ⟨ha,_,hj⟩ := certified i
  obtain ⟨hr,hb⟩ := hj hi
  have hu : 1923332450 ≤ a i := le_trans (by decide : 1923332450 ≤ 2122297000) ha
  have ht : (16*89550240000:ℝ)*a i ≤ (ratio i:ℝ)*a (prev i) := by exact_mod_cast hr
  have hv : (ratio i:ℝ)*b (prev i) + 16*(delta i:ℝ)*851369444960000 +
      14*89550240000*1270000000000 ≤ (16*89550240000:ℝ)*b i := by exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) m)
  have h₂ := mul_le_mul_of_nonneg_left (below m (prev i)) (Nat.cast_nonneg (α:=ℝ) (ratio i))
  have h₃ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (delta i))
  have hδ : (delta i:ℝ)=(a i:ℝ)-1923332450 := delta_eq hu
  have hR : (ratio i:ℝ)=17*89550240000+16*((a i:ℝ)-1923332450) := by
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
a fourteen-bit pointwise loss bound before summing over physical sites. -/
theorem split {m h : ℕ} (hh : β m + g * (1.58496*(21+(h:ℝ))) ≤ D) :
    (∀ j, j ≤ m+h → β j = κ*j) ∨
    16*β (m+h) - 17*β m - 16*α*h ≤ -(1.585/20)*h-14 := by
  by_cases hi : peak (m+h) = 0
  · left
    intro j hj
    have h₁ : β (m+h) = κ*((m+h:ℕ):ℝ) := by rw [β,hi,initial]
    exact le_antisymm (by linarith only [slope hj,h₁]) (floor j)
  · exact Or.inr (certified_step _ hi hh)

theorem calendar :
    M+1+17516+4904=156000 ∧
    100000000*23399+41503751*(156000+7412) ≤ 100000000*91326+50000000 ∧
    91717+3*(156000+7412)+4 ≤ 2^20 ∧
    241*(14233-6972+7) ≤ 100*17516 := by decide

#print axioms split
#print axioms calendar
#print axioms discard
#print axioms handoff
end Relay

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
