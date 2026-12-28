module
public import D37OriginAverage
public import D37OriginBills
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

open PhysicalProof

namespace Kernel.Rule
variable {k : Kernel} (p : Rule k) {j b x : ℕ}

def fits := p.Q ∣ 3^21

theorem replicate (h : p.fits) (j : ℕ) :
    ∃ m : ℕ, 0 < m ∧ 3^(depth j) = p.stride (j+1)*m := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,Nat.pos_of_ne_zero ?_,?_⟩
  · intro he
    rw [he,mul_zero] at hm
    exact (by positivity : (3:ℕ)^21≠0) hm
  · rw [depth,pow_add,hm,stride]
    ring

theorem common_drop (h : p.fits) (j : ℕ) (hb : b≤11) :
    Ray.normalizedMean (depth j) (fun x => k.drop j x b)=p.δ j b := by
  obtain ⟨m,hm,hq⟩ := p.replicate h j
  rw [real_mean,hq]
  exact avg_replicate m hm (fun x d => p.period_drop j x b d hb)

theorem common_value (h : p.fits) (j x : ℕ) (hb : b≤11) :
    k.drop j (x%3^(depth j)) b=k.drop j x b := by
  obtain ⟨m,hm,hq⟩ := p.replicate h j
  rw [hq]
  exact spatial (f:=fun z => k.drop j z b) m hm (fun y d => p.period_drop j y b d hb) x

theorem common_moment (h : p.fits) (j : ℕ) (hb : b≤11) :
    ∑ x ∈ range (3^(depth j)), p.moment (j+1) x b ≤ (3:ℝ)^(depth j) := by
  obtain ⟨m,hm,hq⟩ := p.replicate h j
  have ha : avg (3^(depth j)) (fun x => p.moment (j+1) x b) ≤ 1 := by
    rw [hq,avg_replicate (N:=p.stride (j+1)) (f:=fun x => p.moment (j+1) x b) m hm
      (fun x d => p.period_moment _ _ _ _ hb)]
    exact p.average_moment _ hb
  rw [avg,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity),one_mul] at ha
  exact ha

theorem common_moment_value (h : p.fits) (j x : ℕ) (hb : b≤11) :
    p.moment (j+1) (x%3^(depth j)) b=p.moment (j+1) x b := by
  obtain ⟨m,hm,hq⟩ := p.replicate h j
  rw [hq]
  exact spatial (f:=fun z => p.moment (j+1) z b) m hm
    (fun y d => p.period_moment _ _ _ _ hb) x

end Kernel.Rule

namespace Kernel
variable (k : Kernel) {θ : ℝ} {x b j : ℕ}

/-- Pointwise ambient charges, using the same physical threshold in every
profile. These sum over the actual odd valuation classes at each height. -/
def layer (b j : ℕ) (c θ : ℝ) (x : ℕ) :=
  k.drop j (x%3^(depth j)) b * Ray.stripAt (depth j) 14233 x c θ

def lateFactor (j : ℕ) := e (201*κ₀-1.5*κ₀*(j+1:ℕ))

def opening (θ : ℝ) (x : ℕ) :=
  ∑ j ∈ range 8980, lateFactor j*k.layer 0 j c₀ θ x

def labels := if k.credit then 12 else 1

def subsequent (w : Row) (θ : ℝ) (x : ℕ) :=
  ∑ b ∈ range k.labels, ∑ j ∈ range 8980, e (-w.B)*k.layer b j w.c θ x

theorem label_bound {b : ℕ} (h : b∈range k.labels) : b≤11 := by
  have hh := mem_range.mp h
  unfold labels at hh;split at hh <;> omega

theorem tag_mem (j y : ℕ) : k.tag j y ∈ range k.labels := by
  rw [mem_range,labels,tag]
  split
  · exact Nat.lt_succ_of_le (label_le j y)
  · decide

theorem layer_nn (c : ℝ) (ht : 1≤θ) (hb : b≤11) (j x : ℕ) :
    0 ≤ k.layer b j c θ x :=
  mul_nonneg (k.drop_bounds _ _ hb).1 (Ray.strip_nn _ _ _ (zero_le_one.trans ht))

theorem opening_nn (ht : 1≤θ) (x : ℕ) : 0 ≤ k.opening θ x :=
  sum_nonneg fun j _ => mul_nonneg (e_pos _).le (k.layer_nn _ ht (by decide) j x)

theorem subsequent_nn (w : Row) (ht : 1≤θ) (x : ℕ) : 0 ≤ k.subsequent w θ x :=
  sum_nonneg fun _ hb => sum_nonneg fun j _ =>
    mul_nonneg (e_pos _).le (k.layer_nn _ ht (k.label_bound hb) j x)

variable {k} (p : k.Rule)
include p in
theorem layer_eq (h : p.fits) {θ : ℝ} (ht : 1 ≤ θ) (hx : x<top)
    (ho : Odd x) (hu : x%3≠0) (hinc : Ray.Incident (depth j) x θ) (i : ℕ) (c : ℝ) :
    k.layer (k.tag i x) j c θ x = k.delta i x j*(x:ℝ)^(c-1) := by
  rw [layer,p.common_value h j x (k.tag_le i x),k.drop_physical ho hu,
      Ray.charge_strip hx ht hinc]
  rfl

include p in
theorem ticks_later (h : p.fits) (w : Row) (ht : 1≤θ) (hx : x<top)
    (ho : Odd x) (hu : x%3 ≠ 0) (i : ℕ) :
    e (-w.B)*(x:ℝ)^(w.c-1)*k.ticks i x θ ≤ k.subsequent w θ x := by
  refine le_trans ?_ (single_le_sum (f:=fun b => ∑ j ∈ range 8980,
    e (-w.B)*k.layer b j w.c θ x) (fun b hb => sum_nonneg
      (fun j _ => mul_nonneg (e_pos _).le (k.layer_nn _ ht (k.label_bound hb) j x)))
    (k.tag_mem i x))
  rw [ticks,mul_sum]
  apply sum_le_sum
  intro j _
  split
  · rename_i hinc
    rw [layer_eq p h ht hx ho hu hinc]
    exact le_of_eq (by ring)
  · rw [mul_zero]
    exact mul_nonneg (e_pos _).le (k.layer_nn _ ht (k.tag_le _ _) _ _)

namespace Rule
variable {k : Kernel} (p : Rule k) {j b : ℕ} (g : Grid)

theorem late_price (hm : p.fits) (hs : p.s=lateSlope) :
    g.law.avg (fun i => ∑ x ∈ range roof, k.opening (g.cut i) x) ≤
      Ray.reserve (p.μ 0) g.law.moment := by
  have h (j : ℕ) (hj : j < 8980) :
      g.law.avg (fun i => ∑ x ∈ range roof, lateFactor j*k.layer 0 j c₀ (g.cut i) x) ≤
        (((3:ℝ)^c₀)^21 * (Ray.G 1*(d c₀-1))*e (201*κ₀))*
          (e (p.s*(j+1:ℕ))*p.δ j 0) := by
    have h₀ := Ray.physical_primary g (depth_lt hj) (by decide)
      (by decide : 14233 ≤ 14234) (V:=fun x => k.drop j x 0)
      (fun x => (k.drop_bounds _ _ (by decide)).1) roof
    rw [p.common_drop hm j (by decide)] at h₀
    simp only [← mul_sum]
    rw [Ray.avg_mul]
    have hn : 0 ≤ Ray.G 1 * (d c₀ - 1) := mul_nonneg
      (by linarith only [Ray.G_bounds.1]) (by linarith only [d₀_bounds.1])
    have hd := p.δ_nn j (by decide : 0≤11)
    have h₁ := (strip_scale (by norm_num [c₀] : 0 ≤ c₀) j)
    have h₂ := h₀.trans (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hd hn))
    refine (mul_le_mul_of_nonneg_left h₂ (e_pos (201*κ₀-1.5*κ₀*(j+1:ℕ))).le).trans ?_
    have hh : e (201*κ₀-1.5*κ₀*(j+1:ℕ))*e (1.585*c₀*(j+1:ℕ)) ≤
       e (201*κ₀)*e (p.s*(j+1:ℕ)) := by
      rw [← e_add,← e_add,hs]
      apply e_mono
      linarith only [mul_le_mul_of_nonneg_right late_rate (Nat.cast_nonneg (α:=ℝ) (j+1))]
    have hl := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ ((3:ℝ)^c₀)^21 * (Ray.G 1*(d c₀-1))*p.δ j 0 by positivity)
    linarith only [hl]
  have hf (i : ℕ) : (∑ x ∈ range roof, k.opening (g.cut i) x) =
      ∑ j ∈ range 8980, ∑ x ∈ range roof, lateFactor j*k.layer 0 j c₀ (g.cut i) x := sum_comm
  simp only [hf]
  rw [Ray.avg_sum]
  refine (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans ?_
  rw [← mul_sum]
  have hn : 0 ≤ Ray.G 1 * (d c₀ - 1) := mul_nonneg
    (by linarith only [Ray.G_bounds.1]) (by linarith only [d₀_bounds.1])
  have he := e_pos (201*κ₀)
  refine (mul_le_mul_of_nonneg_left (p.record_bound 8980 (by decide : 0≤11))
    (show 0 ≤ ((3:ℝ)^c₀)^21*(Ray.G 1*(d c₀-1))*e (201*κ₀) by positivity)).trans_eq ?_
  rw [Ray.reserve,g.marker]
  unfold c₀
  ring

end Rule
end Kernel

#print axioms Kernel.Rule.common_drop
#print axioms Kernel.ticks_later
#print axioms Kernel.Rule.late_price

namespace Kernel.Rule
variable {k : Kernel} (p : Rule k) (g : Grid) {w : Row}

theorem later_price (hm : p.fits) (hs : p.s=w.slope)
    (hw : Admissible w) (hμ : ∑ b ∈ range k.labels, p.μ b ≤ 1) :
    g.law.avg (fun i => ∑ x ∈ range roof, k.subsequent w (g.cut i) x) ≤ w.bell := by
  have hc : c₀ ≤ w.c := by unfold c₀;linarith only [hw.low,hw.monotone]
  have hc' : 0 < w.c := lt_of_lt_of_le (by norm_num [c₀]) hc
  have hu : w.c ≤ 0.072 := by linarith only [hw.high]
  have hd := sub_nonneg.mpr (d_bound hc'.le (by linarith only [hu])).1
  have h₀ : ((3:ℝ)^w.c)^21 ≤ (3:ℝ)^(22*w.c) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith only [hc'])
  let C := (3:ℝ)^(22*w.c)*(9*(d w.c-1)/(2*w.c))*e w.tritExp
  have hC : 0 ≤ C := by unfold C;have he := e_pos w.tritExp;positivity
  have hh (b j : ℕ) (hb : b≤11) (hj : j<8980) :
      g.law.avg (fun i => ∑ x ∈ range roof, e (-w.B)*k.layer b j w.c (g.cut i) x) ≤
        C*(e (p.s*(j+1:ℕ))*p.δ j b) := by
    have h₁ := Ray.physical_later g (depth_lt hj) (by decide)
      (by decide : 14233 ≤ 14234) (V:=fun x => k.drop j x b)
      (fun x => (k.drop_bounds _ _ hb).1) roof hc hu
    rw [p.common_drop hm j hb] at h₁
    have h₂ := (strip_scale hc'.le j).trans
      (mul_le_mul_of_nonneg_right h₀ (e_pos _).le)
    have hδ := p.δ_nn j hb
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (mul_nonneg hδ (by positivity)))
    simp only [← mul_sum]
    rw [Ray.avg_mul]
    refine (mul_le_mul_of_nonneg_left h₃ (e_pos (-w.B)).le).trans ?_
    have he : e (-w.B)*e (1.585*w.c*(j+1:ℕ)) ≤ e w.tritExp*e (p.s*(j+1:ℕ)) := by
      rw [← e_add,← e_add,hs]
      have h4 : ((j+1:ℕ):ℝ) ≤ 8980 := by exact_mod_cast (Nat.succ_le_iff.mpr hj)
      have h5 := mul_le_mul
        (le_max_right (0:ℝ) (1.585*w.c-w.slope)) h4 (by positivity) (le_max_left _ _)
      unfold Row.tritExp
      exact e_mono (by linarith only [h5])
    have hl := mul_le_mul_of_nonneg_right he
      (show 0 ≤ (3:ℝ)^(22*w.c)*(9*(d w.c-1)/(2*w.c))*p.δ j b by positivity)
    unfold C
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl]
  have hf (i : ℕ) : (∑ x ∈ range roof, k.subsequent w (g.cut i) x) =
      ∑ b ∈ range k.labels, ∑ j ∈ range 8980, ∑ x ∈ range roof,
        e (-w.B)*k.layer b j w.c (g.cut i) x := by
    unfold subsequent
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [hf]
  rw [Ray.avg_sum]
  calc
    _ ≤ ∑ b ∈ range k.labels, C*(p.μ b/17) := by
      apply sum_le_sum
      intro b hb
      have hl := k.label_bound hb
      rw [Ray.avg_sum]
      refine (sum_le_sum (fun j hj => hh b j hl (mem_range.mp hj))).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (p.record_bound 8980 hl) hC
    _ ≤ _ := by
      rw [← mul_sum,← sum_div]
      refine (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hμ (by norm_num : (0:ℝ)≤17)) hC).trans_eq ?_
      unfold C Row.bell
      ring

#print axioms later_price
end Kernel.Rule

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
