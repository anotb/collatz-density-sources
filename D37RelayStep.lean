module
public import D37RelayVal
public import D37RelayPlan
public import D37OriginTotal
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

namespace Kernel
variable (k : Kernel) {b : ℕ}

theorem flex_mono (w : ℕ → ℝ) (n m x : ℕ) (hb : b ≤ 11) {z t : ℝ} (ht : z ≤ t) :
    k.flex w n m x b z ≤ k.flex w n m x b t := by
  induction n generalizing m x b z t with
  | zero => exact mul_le_mul_of_nonneg_left ht (k.value_nonneg _ hb)
  | succ n ih =>
    rw [flex,flex]
    exact div_le_div_of_nonneg_right (k.act_mono fun y _ hl => ih _ y hl
      (mul_le_mul_of_nonneg_left (min_le_min_right _ ht) (k.carry_nonneg x hb))) (e_pos _).le

theorem flex_time (p : k.Rule) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (n m x : ℕ) (hb : b ≤ 11) {z : ℝ} (hz : 0 ≤ z) :
    k.flex w (n+1) m x b z ≤ k.flex w n m x b z := by
  induction n generalizing m x b z with
  | zero => exact (p.flex_cap w hw 1 m x hb hz).2
  | succ n ih =>
    rw [flex,flex]
    exact div_le_div_of_nonneg_right (k.act_mono fun y _ hl => ih _ y hl
      (mul_nonneg (k.carry_nonneg x hb) (le_min hz (hw m).le))) (e_pos _).le

theorem full_cap (w : ℕ → ℝ) (n m x : ℕ) (hb : b ≤ 11) (z : ℝ) :
    k.flex w (n+1) m x b z ≤ k.flex w (n+1) m x b (w m) := by
  rw [flex,flex,min_self]
  exact div_le_div_of_nonneg_right (k.act_mono fun y _ hl => k.flex_mono w _ _ y hl
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (k.carry_nonneg x hb))) (e_pos _).le

def window (m : ℕ) := e (k.κ*m-Relay.β m)
def fund (m n x : ℕ) :=
  e (-(k.κ*m))*k.flex k.window (n+1) m x 0 (k.window m)

theorem window_pos (m : ℕ) : 0 < k.window m := e_pos _

theorem fund_cap (p : k.Rule) (m n x : ℕ) :
    0 ≤ k.fund m n x ∧ k.fund m n x ≤ e (-Relay.β m)*k.value x 0 := by
  have h := p.flex_cap k.window k.window_pos (n+1) m x (by decide : 0≤11) (k.window_pos m).le
  refine ⟨mul_nonneg (e_pos _).le h.1, (mul_le_mul_of_nonneg_left h.2 (e_pos _).le).trans_eq ?_⟩
  rw [mul_comm (k.value x 0),← mul_assoc,window,← e_add]
  ring_nf

theorem fund_zero (p : k.Rule) (m x : ℕ) :
    k.fund m 0 x = e (-Relay.β m)*k.value x 0 := by
  rw [fund,p.flex_one k.window m x (by decide : 0≤11),min_self,
    mul_comm (k.value x 0),← mul_assoc,window,← e_add]
  ring_nf

theorem fund_anti (p : k.Rule) (m x : ℕ) : Antitone (fun n => k.fund m n x) :=
  antitone_nat_of_succ_le fun j => mul_le_mul_of_nonneg_left
    (k.flex_time p k.window k.window_pos (j+1) m x (by decide) (k.window_pos m).le)
    (e_pos _).le

namespace Rule
variable {k : Kernel} (p : Rule k)

def weighted (n x : ℕ) := k.value x 0 * p.moment n x 0
def scale (j : ℕ) := e (-(1.585*c₀)*(j+1:ℕ)-14)/44
def marked (j : ℕ) (θ : ℝ) (x : ℕ) := scale j *
    (p.weighted (j+1) (x%3^(depth j))*Ray.stripAt (depth j) 14233 x c₀ θ)
def bill (θ : ℝ) (x : ℕ) := ∑ j ∈ range 8980, p.marked j θ x

theorem weighted_nn (n x : ℕ) : 0 ≤ p.weighted n x :=
  mul_nonneg (k.value_nonneg _ (by decide)) (p.moment_nn _ _ (by decide))
theorem scale_nn (j : ℕ) : 0 ≤ scale j := div_nonneg (e_pos _).le (by norm_num)
theorem marked_nn (j : ℕ) {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ p.marked j θ x :=
  mul_nonneg (scale_nn j) (mul_nonneg (p.weighted_nn _ _)
    (Ray.strip_nn _ _ _ (zero_le_one.trans ht)))
theorem bill_nn {θ : ℝ} (ht : 1≤θ) (x : ℕ) : 0 ≤ p.bill θ x :=
  sum_nonneg fun _ _ => p.marked_nn _ ht x

theorem periodic_weight (n x d : ℕ) : p.weighted n (x+p.stride n*d)=p.weighted n x :=
  congrArg₂ (·*·) (p.period_value n x 0 d (by decide)) (p.period_moment n x 0 d (by decide))

theorem common_weight (hm : p.fits) (j : ℕ) :
    Ray.normalizedMean (depth j) (p.weighted (j+1)) ≤ p.μ 0 := by
  obtain ⟨m,hm,hq⟩ := p.replicate hm j
  rw [real_mean,hq,avg_replicate m hm (p.periodic_weight (j+1))]
  exact p.weighted_moment _ (by decide)

theorem weight_at (hm : p.fits) (j x : ℕ) :
    p.weighted (j+1) (x%3^(depth j)) = p.weighted (j+1) x := by
  obtain ⟨m,hm,hq⟩ := p.replicate hm j
  rw [hq]
  exact spatial m hm (p.periodic_weight (j+1)) x

private theorem e_pow (a : ℝ) (n : ℕ) : e a^n = e (a*n) :=
  (Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2) a n).symm

theorem carry_pow (m n : ℕ) :
    e (-(k.κ*m)) * k.window m^17 / (p.growth^n * k.window (m+n)^16) =
    e (16*Relay.β (m+n)-17*Relay.β m-16*p.α*n) := by
  rw [window,window,growth,s,e_pow,e_pow,e_pow,← e_add,← e_add,div_eq_mul_inv,
    ← e_neg,← e_add]
  congr 1
  push_cast
  ring

theorem margin (ha : p.α=Relay.α) (m n x : ℕ) :
    k.fund m n x - k.fund m (n+1) x ≤
      e (16*Relay.β (m+(n+1))-17*Relay.β m-16*Relay.α*(n+1:ℕ)) / 44 * p.weighted (n+1) x := by
  rw [fund,fund,← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (p.flex_loss k.window k.window_pos (n+1) m x (by decide) (k.window_pos m).le)
    (e_pos _).le).trans_eq ?_
  rw [← ha,← p.carry_pow,weighted]
  ring

theorem increment (ha : p.α=Relay.α) (hk : k.κ=Relay.κ) (m j x : ℕ)
    (hh : Relay.β m + Relay.g * (1.58496*(21+(j+1:ℕ))) ≤ Relay.D) :
    k.fund m j x - k.fund m (j+1) x ≤
      e (-(k.κ*m))*k.drop j x 0 + scale j * p.weighted (j+1) x := by
  rcases Relay.split hh with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (scale_nn j) (p.weighted_nn (j+1) x)))
    have hw (i : ℕ) (hi : i ≤ m+(j+1)) : k.window i=1 := by
      rw [window,h i hi,hk,sub_self,e,Real.rpow_zero]
    rw [fund,fund,p.flex_flat k.window j m x (by decide : 0≤11) (fun i _ hi =>
      hw i (by omega)),p.flex_flat k.window (j+1) m x (by decide : 0≤11)
      (fun i _ hi => hw i hi),hw m (by omega),← mul_sub]
    exact le_rfl
  · refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (e_pos _).le (k.drop_bounds j x (by decide : 0≤11)).1))
    refine (p.margin ha m j x).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (e_mono ?_) (by norm_num)) (p.weighted_nn _ _))
    unfold c₀
    linarith only [h]


theorem marked_price (G : Grid) (hm : p.fits) (j : ℕ) (hj : j<8980) :
    G.law.avg (fun i => ∑ x ∈ range roof, p.marked j (G.cut i) x) ≤
      ((3:ℝ)^c₀)^21 * (p.μ 0 * (Ray.G 1*(d c₀-1))) / (44*2^14) := by
  have h := Ray.physical_primary G (depth_lt hj) (by decide)
    (by decide : 14233 ≤ 14234) (p.weighted_nn (j+1)) roof
  have hu : 0 ≤ Ray.G 1*(d c₀-1) :=
    mul_nonneg (by linarith only [Ray.G_bounds.1]) (by linarith only [d₀_bounds.1])
  have hμ : 0 ≤ p.μ 0 := avg_nonneg fun x => k.value_nonneg x (by decide)
  have h₀ := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (p.common_weight hm j) hu) (by positivity))
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right
    (strip_scale (by norm_num [c₀] : 0 ≤ c₀) j) (mul_nonneg hμ hu))
  simp only [marked,← mul_sum]
  rw [Ray.avg_mul]
  refine (mul_le_mul_of_nonneg_left h₁ (scale_nn j)).trans_eq ?_
  have he : e (-(1.585*c₀)*(j+1:ℕ)-14)*e (1.585*c₀*(j+1:ℕ)) = ((2:ℝ)^14)⁻¹ := by
    rw [← e_add,show -(1.585*c₀)*(↑(j+1:ℕ):ℝ)-14+1.585*c₀*(j+1:ℕ) =
      -((14:ℕ):ℝ) by push_cast;ring,e_neg,e_nat]
  unfold scale
  rw [div_eq_mul_inv _ (44*_),mul_inv,← he]
  ring

def excess_price (μ : ℝ) :=
    8980 * (((3:ℝ)^c₀)^21 * (μ * (Ray.G 1*(d c₀-1))) / (44*2^14))

theorem bill_price (G : Grid) (hm : p.fits) :
    G.law.avg (fun i => ∑ x ∈ range roof, p.bill (G.cut i) x) ≤ excess_price (p.μ 0) := by
  have hf (i : ℕ) : (∑ x ∈ range roof, p.bill (G.cut i) x) =
      ∑ j ∈ range 8980, ∑ x ∈ range roof, p.marked j (G.cut i) x := sum_comm
  simp only [hf]
  rw [Ray.avg_sum]
  refine (sum_le_sum (fun j hj => p.marked_price G hm j (mem_range.mp hj))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
  rfl

def insertAt (j : ℕ) (θ : ℝ) (y : ℕ) :=
  lateFactor j*k.layer 0 j c₀ θ y +
  earlyAt θ (1.58496*(21+(j+1:ℕ))) (1.5*(j+1:ℕ)-200) y + p.marked j θ y

theorem insert_nn (j : ℕ) {θ : ℝ} (ht : 1≤θ) (y : ℕ) : 0 ≤ p.insertAt j θ y :=
  add_nonneg (add_nonneg (mul_nonneg (e_pos _).le (k.layer_nn _ ht (by decide) _ _))
    (earlyAt_nn _ _ _ _)) (p.marked_nn j ht y)

variable {θ : ℝ} {m j y : ℕ}

theorem price_at (hm : p.fits) (ha : p.α=Relay.α) (hk : k.κ=Relay.κ)
    (ht : 1 ≤ θ) (h : backLow θ (m+1) y) (hy : y < top)
    (hn : m < Relay.M)
    (hl : Relay.β m + Relay.g * bits y ≤ Relay.D)
    (hinc : Ray.Incident (depth j) y θ) :
    (y:ℝ)^(c₀-1)*(k.fund m j y-k.fund m (j+1) y) ≤ p.insertAt j θ y := by
  have hy' : 0 < y := h.1.pos
  have hu := trit_height θ ht j y hinc
  have ht' : 1.58496*(21+(j+1:ℕ)) ≤ bits y := by
    by_contra! hh
    have he : e (bits y) < e (1.58496*(21+(j+1:ℕ))) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hh
    rw [e_bits hy'] at he
    exact (not_lt_of_ge hu) he
  have hr := (add_le_add_right (mul_le_mul_of_nonneg_left ht'
    (by norm_num [Relay.g] : 0 ≤ Relay.g)) (Relay.β m)).trans hl
  refine (mul_le_mul_of_nonneg_left (p.increment ha hk m j y hr) (by positivity)).trans ?_
  rw [mul_add,insertAt,marked,p.weight_at hm,Ray.charge_strip hy ht hinc]
  refine add_le_add ?_ (le_of_eq (by ring))
  by_cases hd : (↑(m+1:ℕ):ℝ) ≤ 1.5*(j+1:ℕ)-200
  · have hn' : m+1 < 135920 := by unfold Relay.M at hn;omega
    refine le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (e_pos _).le (k.layer_nn c₀ ht (by decide : 0≤11) j y)))
    refine le_trans ?_ (earlyAt_ge h hn' hd hu)
    have he : e (-(k.κ*m)) ≤ 1 := by
      rw [hk]
      have hκ : 0 ≤ Relay.κ := by norm_num [Relay.κ]
      exact (e_mono (neg_nonpos.mpr (mul_nonneg hκ (Nat.cast_nonneg m)))).trans_eq
        (by simp [e])
    have hb := k.drop_bounds j y (by decide : 0≤11)
    have hf := (mul_le_of_le_one_left hb.1 he).trans hb.2
    exact (mul_le_of_le_one_right (by positivity) hf).trans_eq (by norm_num [c₀])
  · refine le_trans ?_ (le_add_of_nonneg_right (earlyAt_nn _ _ _ _))
    have he : e (-(k.κ*m)) ≤ lateFactor j := by
      apply e_mono
      rw [hk]
      unfold κ₀ Relay.κ
      push_cast at hd ⊢
      linarith only [hd]
    rw [layer,p.common_value hm j y (by decide : 0≤11),Ray.charge_strip hy ht hinc]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he
      (mul_nonneg (k.drop_bounds j y (by decide : 0≤11)).1 (by positivity)))
    ring

theorem tick_price (hm : p.fits) (ha : p.α=Relay.α) (hk : k.κ=Relay.κ)
    (ht : 1 ≤ θ) (h : backLow θ (m+1) y) (hy : y < top) (hx : collatzAccel y < top)
    (hn : m < Relay.M)
    (hl : Relay.β m + Relay.g * bits y ≤ Relay.D) :
    (y:ℝ)^(c₀-1)*k.fund m (left θ (collatzAccel y)) y ≤
      (y:ℝ)^(c₀-1)*k.fund m (horizon θ y) y + (k.initial θ y + p.bill θ y) := by
  have h₁ (n : ℕ) (hh : n ≤ horizon θ y) :
      (y:ℝ)^(c₀-1)*k.fund m (left θ (collatzAccel y)) y ≤
      (y:ℝ)^(c₀-1)*k.fund m n y + ∑ j ∈ range n, p.insertAt j θ y := by
    induction n with
    | zero =>
      rw [sum_range_zero,add_zero]
      exact mul_le_mul_of_nonneg_left (k.fund_anti p m y (Nat.zero_le (left θ (collatzAccel y)))) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    | succ n ih =>
      by_cases h' : left θ (collatzAccel y) ≤ n
      · have he := p.price_at hm ha hk ht h hy hn hl (difference_incident ht hy hx h' hh)
        rw [sum_range_succ]
        linarith only [ih (by omega),he]
      · exact (mul_le_mul_of_nonneg_left
          (k.fund_anti p m y (show n+1 ≤ left θ (collatzAccel y) by omega))
          (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) y) (c₀-1))).trans (le_add_of_nonneg_right
            (sum_nonneg (fun j _ => p.insert_nn j ht y)))
  refine (h₁ _ le_rfl).trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (horizon_bound θ y))
    (fun j _ _ => p.insert_nn j ht y)).trans ?_
  simp only [insertAt,sum_add_distrib,initial,firstEarly,opening,bill]
  exact add_le_add (le_add_of_nonneg_right (firstFast_nn θ y)) le_rfl

#print axioms increment
#print axioms tick_price
#print axioms bill_price
#print axioms common_weight

end Rule
end Kernel

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
