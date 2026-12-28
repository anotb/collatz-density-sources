module
public import D37OriginAccounts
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
variable {k : Kernel} (p : Rule k) (g : Grid) (v : Duration.Profile)

theorem labelled_price {w : Row} (hm : p.fits) (hs : p.s=w.slope)
    (hw : Admissible w) (hμ : ∑ b ∈ range k.labels, p.μ b ≤ 5) :
    g.law.avg (fun i => ∑ x ∈ range roof, k.subsequent w (g.cut i) x) ≤ 5*w.bell := by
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


theorem credit_costs :
    third.drop ≤ 120200/10^12 ∧ third.change ≤ 157000/10^12 ∧
    third.bell ≤ 20000/10^12 := by
  have hp : 0 < third.c := by norm_num [third]
  constructor
  · have hb := e_down 70 (show -third.b ≤ -(↑(70:ℕ):ℝ) by norm_num [third])
    have hd := e_down 27 (show third.prev*third.t-third.b ≤ -(↑(27:ℕ):ℝ) by
      simpa using third_ok.gap)
    rw [Row.drop]
    refine (add_le_add hb (div_le_div_of_nonneg_right hd (by norm_num [third]))).trans ?_
    norm_num [third]
  have hs : 1.06 ≤ e third.slope := by
    unfold e
    apply power_bottom 3 35 <;> norm_num [third,Row.slope]
  constructor
  · have hd := e_down 35 (show third.shiftExp ≤ -(↑(35:ℕ):ℝ) by simpa using third_ok.change)
    rw [Row.change,div_le_iff₀ (by linarith only [hs] : 0 < 44*(e third.slope-1))]
    norm_num at hd
    linarith only [hs,hd]
  · have hr := e_down 27 (show third.tritExp ≤ -(↑(27:ℕ):ℝ) by simpa using third_ok.record)
    have hpow : (3:ℝ)^(22*third.c) ≤ 6 := by
      apply power_top 8 5 <;> norm_num [third]
    obtain ⟨hD,hD'⟩ := d_bound hp.le (by norm_num [third])
    have hleft : 9*e third.tritExp * (3:ℝ)^(22*third.c)*(d third.c-1) ≤
        9*((2:ℝ)^27)⁻¹ * 6 * (0.12) := by
      have hpos := e_pos third.tritExp
      have h0 : 0 ≤ d third.c-1 := sub_nonneg.mpr hD
      gcongr
      linarith only [hD']
    rw [Row.bell,div_le_iff₀ (by positivity : 0 < 34*third.c)]
    exact hleft.trans (by norm_num [third])

include v in
theorem credit_price (hm : p.fits) (hs : p.s=third.slope)
    (hμ : ∑ b ∈ range k.labels, p.μ b ≤ 5) :
    g.law.avg (fun i => ∑ y ∈ range roof, p.stage third (g.cut i) y) ≤ 386201/10^12 := by
  simp only [stage,running,sum_add_distrib]
  rw [g.law.add,g.law.add,g.law.add,g.law.add]
  simp only [g.law.const]
  refine (add_le_add (add_le_add (add_le_add
    (add_le_add (p.labelled_price g hm hs third_ok hμ) (exit_bound third_ok))
    (fast_bound v third_ok)) (small_bound third_ok)) (p.replacement_bound hm hs third_ok)).trans ?_
  obtain ⟨_,_,_,h₄,h₅⟩ := third_ok.costs
  obtain ⟨h₁,h₂,h₃⟩ := credit_costs
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem singleton (hk : k.credit=false) : ∑ b ∈ range k.labels, p.μ b ≤ 1 := by
  rw [show k.labels=1 by simp [labels,hk],sum_range_one]
  exact p.μ_cap (by decide)

include v in
theorem stage_price {w : Row} (hw : Admissible w) (hm : p.fits)
    (hs : p.s=w.slope) (hμ : ∑ b ∈ range k.labels, p.μ b ≤ 1) :
    g.law.avg (fun i => ∑ y ∈ range roof, p.stage w (g.cut i) y) ≤ 386201/10^12 := by
  simp only [stage,running,sum_add_distrib]
  rw [g.law.add,g.law.add,g.law.add,g.law.add]
  simp only [g.law.const]
  refine (add_le_add (add_le_add (add_le_add
    (add_le_add (p.later_price g hm hs hw hμ) (exit_bound hw))
    (fast_bound v hw)) (small_bound hw)) (p.replacement_bound hm hs hw)).trans ?_
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hw.costs
  linarith only [h₁,h₂,h₃,h₄,h₅]

include v in
theorem initial_price (hm : p.fits) (hs : p.s=lateSlope) :
    g.law.avg (fun i => ∑ y ∈ range roof, k.initial (g.cut i) y) ≤
      Ray.reserve (p.μ 0) g.law.moment + 2/2^40 := by
  simp only [initial,sum_add_distrib]
  rw [g.law.add,g.law.add]
  have he := g.law.uniform _ _ (fun i hi => firstEarly_bound v (g.support i hi))
  have hf := g.law.uniform _ _ (fun i hi => firstFast_bound v (g.support i hi))
  linarith only [p.late_price g hm hs,he.trans early_small,hf.trans fast₀_small]

end Kernel.Rule

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

theorem mean_eq : t.a₀.μ 0=Ray.normalizedMean 21 (Ray.primaryValue U) := by
  rw [Kernel.Rule.μ,Kernel.real_mean,t.depths.1]
  congr 1
  funext x
  exact Kernel.unrestricted_value (k:=t.policy 1) (c:=Profile.primary) (s:=19/20) (U:=U)
    (fun _ _ => rfl) x 0

theorem credit_mean :
    ∑ b ∈ range (t.policy 99308).labels, t.a₃.μ b ≤ 5 := by
  have h (b : ℕ) (hb : b∈range (t.policy 99308).labels) : t.a₃.μ b ≤ 41/100 := by
    have hm := (t.policy 99308).label_bound hb
    have hp : (0:ℝ) < t.a₃.Q := by exact_mod_cast t.a₃.pos
    have hv (x : ℕ) : (t.policy 99308).value x b ≤ 41/100 := by
      by_cases hx : x%3 = 0
      · rw [Kernel.value,ite_eq_left hx]; norm_num
      · rw [Kernel.credit_value (k:=t.policy 99308) (w:=t.W) rfl]
        exact (Profile.Credit.cap t.credit hx hm).2
    rw [Kernel.Rule.μ,Kernel.avg,div_le_iff₀ hp]
    refine (sum_le_sum fun x _ => hv x).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,show (t.policy 99308).labels=12 from rfl]
  norm_num

theorem invoice_price (g : Grid) (v : Duration.Profile) :
    g.law.avg (fun i => ∑ y ∈ range roof, t.invoice (g.cut i) y) ≤
      Ray.reserve (Ray.normalizedMean 21 (Ray.primaryValue U)) g.law.moment +
      2/2^40 + 3*(386201/10^12) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := t.fit
  obtain ⟨a₀,a₁,a₂,a₃⟩ := t.slopes
  simp only [invoice,sum_add_distrib]
  rw [g.law.add,g.law.add,g.law.add,← t.mean_eq]
  exact (add_le_add (add_le_add (add_le_add (t.a₀.initial_price g v h₀ a₀)
    (t.a₁.stage_price g v first_ok h₁ a₁ (t.a₁.singleton rfl)))
    (t.a₂.stage_price g v second_ok h₂ a₂ (t.a₂.singleton rfl)))
    (t.a₃.credit_price g v h₃ a₃ t.credit_mean)).trans_eq (by ring)

/-- The physical sum is a fixed finite set of odd unit first contacts.
All losses have been integrated, leaving the four table witnesses, two
adjacent profile comparisons, the primary total and the duration witness. -/
theorem mass (q : t.Comparisons) (v : Duration.Profile)
    (hu : Profile.HasTotal Profile.primary U) :
    212841395/10^12 ≤ ∑ y ∈ population, payout U y := by
  obtain ⟨g⟩ := Ray.catalog_exists 9002 14234
  have hl := Ray.low_margin g (by decide) (by decide)
    (Profile.gate t.primary).nonneg (Profile.gate t.primary).upper
    (scaled_mean (Ray.primary_raw t.primary hu))
  have hh := hl.trans (g.law.mono (g:=fun i =>
      (∑ y ∈ range roof, t.invoice (g.cut i) y) + ∑ y ∈ population, payout U y)
    (fun i hi => (t.boundary_balance _ (g.support i hi)).trans
      (add_le_add (sum_le_sum fun y _ => t.invoiced q (g.support i hi) y) le_rfl)))
  rw [g.law.add,g.law.const] at hh
  change 214000000/10^12 + Ray.reserve (Ray.normalizedMean 21 (Ray.primaryValue U)) g.law.moment ≤ _ at hh
  linarith only [hh,t.invoice_price g v]

theorem physical (q : t.Comparisons) (v : Duration.Profile) (hl : Low)
    (hu : Profile.HasTotal Profile.primary U) :
    Crossings population (payout U) (env U) ∧ Prune.Envelope population (env U) := by
  refine ⟨⟨(by norm_num : (212823458:ℝ)/10^12 ≤ 212841395/10^12).trans (t.mass q v hu),
    ?_,fun _ _ => min_le_left _ _,fun _ _ => min_le_right _ _,
    fun _ hx => (mem_population.mp hx).odd,
    fun _ hx => (mem_population.mp hx).unit,
    fun _ hx => (mem_population.mp hx).height,
    fun _ hx => ((mem_population.mp hx).settles hl).2,
    fun _ hx => ((mem_population.mp hx).settles hl).1⟩,
    ⟨Ray.primaryValue U,Profile.gate t.primary,fun _ _ => le_rfl⟩⟩
  intro x _
  exact cap_nonneg ((by norm_num : (0:ℝ) ≤ 1/64).trans (le_max_right _ _))

#print axioms credit_mean
#print axioms invoice_price
#print axioms mass
#print axioms physical

end Tables

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
