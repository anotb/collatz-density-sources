module
public import D37OriginFlow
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

/-! A trit transfer on all residue representatives. The physical
trajectory remains deterministic. -/
namespace Kernel
variable (k : Kernel) {x i j b r y : ℕ}

def width := if k.credit then (30:ℕ) else 42

def next (b i : ℕ) := if k.credit then Profile.Credit.label b (i+1) else 0

def tag (j x : ℕ) := if k.credit then label j x else 0

def value (x b : ℕ) := if x%3=0 then (0:ℝ) else k.V x b

def OK (x b i : ℕ) : Prop := (2^(i+1)*x)%3=1 ∧ (k.credit=true → 2 ≤ b+(i+1))

def indices (x b : ℕ) : Finset ℕ := (range k.width).filter (k.OK x b)

def target (x i : ℕ) := (2^(i+1)*x-1)/3

def weight (i : ℕ) : ℝ := ((3:ℝ)/2^(i+1))^k.a

def act (x b : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ i ∈ k.indices x b, k.weight i * F (target x i) (k.next b i)

def Z (x b : ℕ) := k.act x b k.value

def carry (x b : ℕ) := e k.κ * k.value x b / k.Z x b

def val (q : Kernel) : ℕ → ℕ → ℕ → ℝ → ℝ
  | 0,x,b,z => q.value x b * min z 1
  | n+1,x,b,z => q.act x b (fun y l => val q n y l (q.carry x b * min z 1))/e q.κ

def gain (n x b : ℕ) := k.val n x b 1

def drop (n x b : ℕ) := k.gain n x b-k.gain (n+1) x b

theorem tag_le (j x : ℕ) : k.tag j x ≤ 11 := by
  unfold tag;split
  · exact label_le _ _
  · decide

theorem next_le (b i : ℕ) : k.next b i ≤ 11 := by
  unfold next;split
  · exact min_le_left _ _
  · decide

theorem value_nonneg (x : ℕ) (hb : b ≤ 11) : 0 ≤ k.value x b := by
  unfold value;split
  · exact le_rfl
  · rename_i h; exact (k.cap _ _ h hb).1.le

theorem value_le (x : ℕ) (hb : b ≤ 11) : k.value x b ≤ 1 := by
  unfold value;split
  · exact zero_le_one
  · rename_i h;exact (k.cap _ _ h hb).2

theorem weight_pos (i : ℕ) : 0 < k.weight i := by unfold weight; positivity

theorem act_mono {f g : ℕ → ℕ → ℝ}
    (h : ∀ y l, l ≤ 11 → f y l ≤ g y l) : k.act x b f ≤ k.act x b g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ _ (k.next_le _ _)) (k.weight_pos i).le

theorem act_nonneg {f : ℕ → ℕ → ℝ} (x b : ℕ)
    (h : ∀ y l, l ≤ 11 → 0 ≤ f y l) : 0 ≤ k.act x b f :=
  sum_nonneg fun i _ => mul_nonneg (k.weight_pos i).le (h _ _ (k.next_le _ _))

theorem act_const (x b : ℕ) (z : ℝ) :
    k.act x b (fun y l => k.value y l*z) = k.Z x b*z := by
  unfold Z act
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem Z_nonneg (x b : ℕ) : 0 ≤ k.Z x b :=
  k.act_nonneg x b (fun y _ hl => k.value_nonneg y hl)

theorem carry_nonneg (x : ℕ) (hb : b ≤ 11) : 0 ≤ k.carry x b :=
  div_nonneg (mul_nonneg (e_pos _).le (k.value_nonneg _ hb)) (k.Z_nonneg _ _)

theorem val_nn (n x : ℕ) (hb : b ≤ 11) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ k.val n x b z := by
  induction n generalizing x b z with
  | zero => exact mul_nonneg (k.value_nonneg x hb) (le_min hz zero_le_one)
  | succ n ih =>
    rw [val]
    exact div_nonneg (k.act_nonneg _ _ (fun y l hl =>
      ih y hl (mul_nonneg (k.carry_nonneg _ hb) (le_min hz zero_le_one)))) (e_pos _).le

theorem val_cap (n x : ℕ) (hb : b ≤ 11) {z : ℝ} (hz : 0 ≤ z) :
    k.val n x b z ≤ k.value x b * min z 1 := by
  induction n generalizing x b z with
  | zero => exact le_rfl
  | succ n ih =>
    have h₀ := k.carry_nonneg x hb
    have h₁ := mul_nonneg h₀ (le_min hz zero_le_one)
    have h₂ := k.value_nonneg x hb
    have h₃ := e_pos k.κ
    rw [val,div_le_iff₀ h₃]
    refine (k.act_mono (g:=fun y l => k.value y l*(k.carry x b*min z 1)) ?_).trans ?_
    · intro y l hl
      exact (ih y hl h₁).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (k.value_nonneg y hl))
    · rw [k.act_const,carry]
      rcases (k.Z_nonneg x b).eq_or_lt with h|h
      · rw [← h,zero_mul]
        exact mul_nonneg (mul_nonneg h₂ (le_min hz zero_le_one)) h₃.le
      · rw [← mul_assoc,mul_div_cancel₀ _ h.ne']
        exact le_of_eq (by ring)

theorem val_decrease (n x : ℕ) (hb : b ≤ 11) {z : ℝ} (hz : 0 ≤ z) :
    k.val (n+1) x b z ≤ k.val n x b z := by
  induction n generalizing x b z with
  | zero => exact k.val_cap 1 x hb hz
  | succ n ih =>
    rw [val,val]
    exact div_le_div_of_nonneg_right (k.act_mono (fun y _ hl => ih y hl
      (mul_nonneg (k.carry_nonneg x hb) (le_min hz zero_le_one)))) (e_pos _).le

theorem drop_bounds (n x : ℕ) (hb : b ≤ 11) :
    0 ≤ k.drop n x b ∧ k.drop n x b ≤ 1 := by
  refine ⟨sub_nonneg.mpr (k.val_decrease _ _ hb zero_le_one),?_⟩
  exact (sub_le_self _ (k.val_nn _ _ hb zero_le_one)).trans
    ((k.val_cap n x hb zero_le_one).trans
      (by rw [min_self,mul_one];exact k.value_le x hb))

theorem val_zero (n : ℕ) (hx : x%3=0) (b : ℕ) (z : ℝ) : k.val n x b z = 0 := by
  cases n with
  | zero => simp [val,value,hx]
  | succ n =>
    have he : k.indices x b = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro i hi
      have h := (mem_filter.mp hi).2.1
      rw [Nat.mul_mod,hx,mul_zero,Nat.zero_mod] at h
      omega
    rw [val,act,he,sum_empty,zero_div]

theorem target_exact (h : (2^(i+1)*x)%3=1) :
    3*target x i+1=2^(i+1)*x := by
  unfold target
  omega

theorem target_of_child (_hx : Odd x) (hy : y ∈ k.children j x) :
    ∃ i, i+1=Ray.valuation y ∧ i ∈ k.indices x (k.tag j x) ∧ target x i=y := by
  obtain ⟨⟨ho,_,hg,hc⟩,he⟩ := k.mem.mp hy
  have hh := (Ray.isOdd _).mpr ho
  let i := Ray.valuation y-1
  have hi : i+1=Ray.valuation y := Nat.sub_add_cancel hh
  have hw : 2^(i+1)*x=3*y+1 := by rw [hi,← he];exact two_pow_mul_collatzAccel _
  refine ⟨i,hi,mem_filter.mpr ⟨mem_range.mpr ?_,?_,?_⟩,?_⟩
  · unfold width;split
    · rename_i h
      have h₀ := (hc h).1
      omega
    · omega
  · rw [hw];omega
  · intro h;rw [tag,ite_eq_left h,hi,← he];exact (hc h).2
  · rw [target,hw];omega

theorem child_of_target (hx : Odd x) (hi : i ∈ k.indices x (k.tag j x))
    (hu : target x i % 3 ≠ 0) :
    target x i ∈ k.children j x ∧ Ray.valuation (target x i)=i+1 := by
  obtain ⟨hn,hv,hb⟩ := mem_filter.mp hi
  have hh := mem_range.mp hn
  obtain ⟨hg,he⟩ := realize hx (target_exact hv)
  refine ⟨k.mem.mpr ⟨⟨(Ray.isOdd _).mp (by omega),hu,?_,?_⟩,he⟩,hg⟩
  · unfold width at hh;split at hh <;> omega
  · intro hc
    rw [width,ite_eq_left hc] at hh
    rw [hg,he]
    have ht := hb hc
    rw [tag,ite_eq_left hc] at ht
    exact ⟨hh,ht⟩

theorem act_physical (hx : Odd x) (j : ℕ) (f : ℕ → ℕ → ℝ)
    (zero : ∀ y l, y%3=0 → f y l = 0) :
    k.act x (k.tag j x) f =
      ∑ y ∈ k.children j x, k.w y * f y (k.tag (j+1) y) := by
  let S := (k.indices x (k.tag j x)).filter fun i => target x i%3≠0
  have sub : S ⊆ k.indices x (k.tag j x) := filter_subset _ _
  unfold act
  symm
  refine Eq.trans ?_ (sum_subset sub ?_)
  · refine sum_bij (fun y _ => Ray.valuation y-1) ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨i,hg,hi,ht⟩ := k.target_of_child hx hy
      rw [← hg,Nat.add_sub_cancel]
      exact mem_filter.mpr ⟨hi,ht.symm ▸ (k.mem.mp hy).1.2.1⟩
    · intro y hy z hz he
      obtain ⟨i,hg,_,ht⟩ := k.target_of_child hx hy
      obtain ⟨l,hl,_,hu⟩ := k.target_of_child hx hz
      have h : i=l := by omega
      exact ht.symm.trans ((congrArg (target x) h).trans hu)
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      obtain ⟨hh,hg⟩ := k.child_of_target hx ha hb
      exact ⟨target x i,hh,by rw [hg,Nat.add_sub_cancel]⟩
    · intro y hy
      obtain ⟨i,hg,_,ht⟩ := k.target_of_child hx hy
      have h := (k.mem.mp hy).2
      rw [← hg,Nat.add_sub_cancel,ht]
      have hv : k.tag (j+1) y=k.next (k.tag j x) i := by
        unfold tag next
        split <;> simp [label,h,← hg]
      rw [hv,w,weight,hg]
  · intro i hi hn
    have hu : target x i%3=0 := by
      by_contra! he
      exact hn (mem_filter.mpr ⟨hi,he⟩)
    rw [zero _ _ hu,mul_zero]

theorem Z_physical (hx : Odd x) (j : ℕ) : k.Z x (k.tag j x) = k.L j x := by
  rw [Z,k.act_physical hx _ _ (fun y l hy => by simp [value,hy]),L]
  apply sum_congr rfl
  intro y hy
  rw [value,ite_eq_right (k.mem.mp hy).1.2.1]
  rfl

theorem val_physical (hx : Odd x) (hu : x%3 ≠ 0) (j n : ℕ) (z : ℝ) :
    k.val n x (k.tag j x) z = k.potential j x n z := by
  induction n generalizing x j z with
  | zero =>
    rw [val,potential,value,ite_eq_right hu]
    rfl
  | succ n ih =>
    rw [val,k.act_physical hx _ _ (fun y l hy => k.val_zero n hy l _),
      potential,sum_div]
    apply sum_congr rfl
    intro y hy
    have h := (k.mem.mp hy).1
    rw [ih h.1 h.2.1,carry,k.Z_physical hx,value,ite_eq_right hu]
    change k.w y * k.potential _ _ _ (k.nextCap j x z) / e k.κ = _
    ring

theorem drop_physical (hx : Odd x) (hu : x%3 ≠ 0) (j n : ℕ) :
    k.drop n x (k.tag j x) = k.G j x n-k.G j x (n+1) := by
  unfold drop gain
  rw [k.val_physical hx hu,k.val_physical hx hu]
  rfl

#print axioms val_cap
#print axioms drop_bounds
#print axioms act_physical
#print axioms drop_physical

end Kernel

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
