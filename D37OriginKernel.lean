module
public import D37Origin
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

/-- A finite one-letter transfer, with an optional credit label. -/
structure Kernel where
  a : ℝ
  κ : ℝ
  credit : Bool
  V : ℕ → ℕ → ℝ
  ap : 0 ≤ a
  cap : ∀ x j : ℕ, x%3 ≠ 0 → j ≤ 11 → 0 < V x j ∧ V x j ≤ 1

namespace Kernel
variable (k : Kernel)

def v (j x : ℕ) := k.V x (if k.credit then label j x else 0)

theorem v_ok {x : ℕ} (hx : x%3 ≠ 0) (j : ℕ) :
    0 < k.v j x ∧ k.v j x ≤ 1 :=
  k.cap x _ hx (by split;exact label_le _ _;decide)

def accepts (j y : ℕ) : Prop :=
  Odd y ∧ y%3 ≠ 0 ∧ Ray.valuation y ≤ 42 ∧
  (k.credit=true → Ray.valuation y ≤ 30 ∧
    2 ≤ label j (collatzAccel y)+Ray.valuation y)

def children (j x : ℕ) :=
  (range (2^42*x+1)).filter fun y => k.accepts j y ∧ collatzAccel y=x

theorem mem {j x y : ℕ} : y ∈ k.children j x ↔ k.accepts j y ∧ collatzAccel y=x := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨ha,rfl⟩
  refine mem_filter.mpr ⟨mem_range.mpr ?_,ha,rfl⟩
  have h₁ := Nat.mul_le_mul_right (collatzAccel y)
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha.2.2.1)
  have h₂ : 2^(Ray.valuation y)*collatzAccel y = 3*y+1 := two_pow_mul_collatzAccel y
  omega

theorem realize {x g y : ℕ} (ho : Odd x) (he : 3*y+1=2^g*x) :
    Ray.valuation y = g ∧ collatzAccel y=x := by
  have hl : g ≤ Ray.valuation y :=
    (Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ)≠1)
      (by omega : 3*y+1≠0)).mp ⟨x,he⟩
  have hh : Ray.valuation y ≤ g := by
    by_contra! hu
    obtain ⟨d,hd⟩ := (Ray.gated g y).mpr hu
    rw [he,pow_succ,mul_assoc] at hd
    have h₁ := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) hd
    have h₂ := Nat.odd_iff.mp ho
    omega
  have hg := le_antisymm hh hl
  have h₁ : 2^(Ray.valuation y)*collatzAccel y=3*y+1 := two_pow_mul_collatzAccel y
  rw [hg,he] at h₁
  exact ⟨hg,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h₁⟩

/-- Every unit has an admissible child of gap at least two, even when
starting a fresh credit segment. -/
theorem child_exists {x : ℕ} (ho : Odd x) (hu : x%3 ≠ 0) (j : ℕ) :
    (k.children j x).Nonempty := by
  obtain ⟨g,y,ha,hb,hc,hd⟩ : ∃ g y : ℕ, 2 ≤ g ∧ g ≤ 5 ∧
      3*y+1=2^g*x ∧ y%3 ≠ 0 := by
    by_cases h : x%3=1
    · by_cases hh : x%9=7
      · refine ⟨4,(16*x-1)/3,by decide,by decide,?_,?_⟩ <;> norm_num <;> omega
      · refine ⟨2,(4*x-1)/3,by decide,by decide,?_,?_⟩ <;> norm_num <;> omega
    · by_cases hh : x%9=8
      · refine ⟨5,(32*x-1)/3,by decide,by decide,?_,?_⟩ <;> norm_num <;> omega
      · refine ⟨3,(8*x-1)/3,by decide,by decide,?_,?_⟩ <;> norm_num <;> omega
  obtain ⟨hg,hx⟩ := realize ho hc
  refine ⟨y,k.mem.mpr ⟨⟨(Ray.isOdd _).mp (by omega),hd,by omega,?_⟩,hx⟩⟩
  intro _
  omega

def w (y : ℕ) : ℝ := ((3:ℝ)/2^(Ray.valuation y))^k.a

def L (j x : ℕ) : ℝ := ∑ y ∈ k.children j x, k.w y * k.v (j+1) y

theorem w_pos (y : ℕ) : 0 < k.w y := by unfold w;positivity

theorem L_pos {x : ℕ} (ho : Odd x) (hu : x%3 ≠ 0) (j : ℕ) : 0 < k.L j x :=
  sum_pos (fun y hy => mul_pos (k.w_pos y)
    (k.v_ok (k.mem.mp hy).1.2.1 _).1) (k.child_exists ho hu j)

def nextCap (j x : ℕ) (z : ℝ) := e k.κ * k.v j x / k.L j x * min z 1

/-- Exact clipped path recurrence. The argument z stores the upper bound
on the running minimum when prices are measured at the current site. -/
def potential (q : Kernel) (j x : ℕ) : ℕ → ℝ → ℝ
  | 0,z => q.v j x * min z 1
  | n+1,z => ∑ y ∈ q.children j x, q.w y / e q.κ *
      potential q (j+1) y n (q.nextCap j x z)

def G (j x n : ℕ) := k.potential j x n 1

theorem cap_pos {x : ℕ} (ho : Odd x) (hu : x%3 ≠ 0) (j : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ k.nextCap j x z := by
  unfold nextCap
  exact mul_nonneg (div_nonneg (mul_pos (e_pos _) (k.v_ok hu j).1).le
    (k.L_pos ho hu j).le) (le_min hz zero_le_one)

theorem potential_bounds {x : ℕ} (ho : Odd x) (hu : x%3 ≠ 0)
    (j n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ k.potential j x n z ∧ k.potential j x n z ≤ k.v j x * min z 1 := by
  induction n generalizing x j z with
  | zero =>
    rw [potential]
    exact ⟨mul_nonneg (k.v_ok hu j).1.le (le_min hz zero_le_one),le_rfl⟩
  | succ n ih =>
    have hp := k.cap_pos ho hu j hz
    have he := e_pos k.κ
    rw [potential]
    constructor
    · refine sum_nonneg ?_
      intro y hy
      have ha := (k.mem.mp hy).1
      exact mul_nonneg (div_nonneg (k.w_pos y).le he.le)
        (ih ha.1 ha.2.1 (j+1) hp).1
    · calc
        _ ≤ ∑ y ∈ k.children j x,
            k.w y*k.v (j+1) y*(k.nextCap j x z/e k.κ) := by
          refine sum_le_sum ?_
          intro y hy
          have ha := (k.mem.mp hy).1
          have hv := (ih ha.1 ha.2.1 (j+1) hp).2
          have hp' := hv.trans (mul_le_mul_of_nonneg_left (min_le_left _ _)
            (k.v_ok ha.2.1 _).1.le)
          exact (mul_le_mul_of_nonneg_left hp' (div_nonneg (k.w_pos y).le he.le)).trans_eq
            (by ring)
        _ = _ := by
          rw [← sum_mul]
          change k.L j x * _ = _
          have hl := k.L_pos ho hu j
          unfold nextCap
          field_simp

theorem decrease {x : ℕ} (ho : Odd x) (hu : x%3 ≠ 0) (j n : ℕ)
    {z : ℝ} (hz : 0 ≤ z) : k.potential j x (n+1) z ≤ k.potential j x n z := by
  induction n generalizing x j z with
  | zero => exact (k.potential_bounds ho hu j 1 hz).2
  | succ n ih =>
    rw [potential,potential]
    refine sum_le_sum ?_
    intro y hy
    have ha := (k.mem.mp hy).1
    exact mul_le_mul_of_nonneg_left (ih ha.1 ha.2.1 _ (k.cap_pos ho hu j hz))
      (div_nonneg (k.w_pos y).le (e_pos _).le)

theorem monotone {x : ℕ} (ho : Odd x) (hu : x%3 ≠ 0) (j n : ℕ)
    {z z' : ℝ} (hz : z ≤ z') : k.potential j x n z ≤ k.potential j x n z' := by
  induction n generalizing x j z z' with
  | zero =>
    simp only [potential]
    exact mul_le_mul_of_nonneg_left (min_le_min hz le_rfl) (k.v_ok hu j).1.le
  | succ n ih =>
    simp only [potential]
    refine sum_le_sum ?_
    intro y hy
    have ha := (k.mem.mp hy).1
    have h₁ := mul_le_mul_of_nonneg_left (min_le_min hz (le_refl (1:ℝ)))
      (div_nonneg (mul_pos (e_pos k.κ) (k.v_ok hu j).1).le (k.L_pos ho hu j).le)
    exact mul_le_mul_of_nonneg_left (ih ha.1 ha.2.1 _ h₁)
      (div_nonneg (k.w_pos y).le (e_pos _).le)

theorem any_cap {x : ℕ} (ho : Odd x) (hu : x%3 ≠ 0) (j n : ℕ) (z : ℝ) :
    k.potential j x n z ≤ k.G j x n := by
  have h : k.potential j x n z = k.potential j x n (min z 1) := by
    cases n <;> simp [potential,nextCap]
  rw [h]
  exact k.monotone ho hu j n (min_le_right _ _)

#print axioms child_exists
#print axioms potential_bounds
#print axioms decrease
#print axioms any_cap

end Kernel

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
