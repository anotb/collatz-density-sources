module
public import D37OriginFees
public import D37OriginDates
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

variable {n y : ℕ} {θ : ℝ}

theorem later_ok (hn : 44346 ≤ n) : Admissible (phase n) := by
  rw [phase,ite_eq_right (not_lt.mpr hn)]
  split
  · exact first_ok
  split
  · exact second_ok
  · exact third_ok

namespace Kernel
variable (k : Kernel)

def initial (θ : ℝ) (y : ℕ) := k.opening θ y + firstEarly θ y + firstFast θ y
def running (w : Row) (θ : ℝ) (y : ℕ) := k.subsequent w θ y + earlyExit w y + fast w y

theorem initial_nn (ht : 1≤θ) (y : ℕ) : 0 ≤ k.initial θ y :=
  add_nonneg (add_nonneg (k.opening_nn ht y) (firstEarly_nn θ y)) (firstFast_nn θ y)

theorem running_nn (w : Row) (ht : 1≤θ) (y : ℕ) : 0 ≤ k.running w θ y :=
  add_nonneg (add_nonneg (k.subsequent_nn _ ht y) (parcel_nn _ _ _ _)) (fast_nn _ _)

theorem running_covers (w : Row) (ht : 1≤θ) (y : ℕ) :
    k.subsequent w θ y ≤ k.running w θ y ∧ earlyExit w y ≤ k.running w θ y ∧
    fast w y ≤ k.running w θ y := by
  have h₁ := k.subsequent_nn w ht y
  have h₂ : 0 ≤ earlyExit w y := parcel_nn _ _ _ _
  have h₃ := fast_nn w y
  unfold running
  exact ⟨(le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃),
    (le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃),
    le_add_of_nonneg_left (add_nonneg h₁ h₂)⟩

namespace Rule
variable {k : Kernel} (p : k.Rule)

def stage (w : Row) (θ : ℝ) (y : ℕ) :=
  k.running w θ y + smallRoot w y + p.replacement w y

theorem stage_nn (w : Row) (ht : 1≤θ) (y : ℕ) : 0 ≤ p.stage w θ y :=
  add_nonneg (add_nonneg (k.running_nn w ht y) (parcel_nn _ _ _ _)) (p.replacement_nn _ _)

theorem stage_covers (w : Row) (ht : 1≤θ) (y : ℕ) :
    k.running w θ y ≤ p.stage w θ y ∧ smallRoot w y ≤ p.stage w θ y ∧
    p.replacement w y ≤ p.stage w θ y := by
  have h₁ := k.running_nn w ht y
  have h₂ : 0 ≤ smallRoot w y := parcel_nn _ _ _ _
  have h₃ := p.replacement_nn w y
  unfold stage
  exact ⟨(le_add_of_nonneg_right h₂).trans (le_add_of_nonneg_right h₃),
    (le_add_of_nonneg_left h₁).trans (le_add_of_nonneg_right h₃),
    le_add_of_nonneg_left (add_nonneg h₁ h₂)⟩

theorem initial_ticks (hp : p.fits) (hk : k.credit=false) (ht : 1≤θ) (h : Live θ n y)
    (i : ℕ) (hn : n<44346) :
    e (-κ₀*((n:ℝ)-1)) * (y:ℝ)^(c₀-1) * k.ticks i y θ ≤ k.opening θ y + firstEarly θ y := by
  have ho := h.spec.2.2.1
  have hu := h.spec.2.2.2.1
  have ht' : k.tag i y = 0 := by simp [tag,hk]
  rw [ticks,mul_sum,opening,firstEarly,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have h₀ : 0 ≤ lateFactor j*k.layer 0 j c₀ θ y := mul_nonneg (e_pos _).le
    (k.layer_nn c₀ ht (by decide : 0≤11) j y)
  split
  · rename_i hinc
    have he := Kernel.layer_eq p hp ht h.spec.2.1.2 ho hu hinc i c₀
    rw [ht'] at he
    by_cases ha : (n:ℝ) ≤ 1.5*(j+1:ℕ)-200
    · refine le_trans ?_ (le_add_of_nonneg_left h₀)
      refine le_trans ?_ (earlyAt_ge h.back (by omega) ha (trit_height θ ht j y hinc))
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from h.spec.1)
      have hr : e (-κ₀*((n:ℝ)-1)) ≤ 1 := by
        have hs := e_mono (mul_nonpos_of_nonpos_of_nonneg (by norm_num [κ₀] : -κ₀ ≤ 0)
          (sub_nonneg.mpr hn'))
        simpa only [e,Real.rpow_zero] using hs
      have hd : k.delta i y j ≤ 1 := by
        rw [delta,← k.drop_physical ho hu]
        exact (k.drop_bounds j y (k.tag_le i y)).2
      refine (mul_le_of_le_one_right (mul_nonneg (e_pos _).le (by positivity)) hd).trans ?_
      refine (mul_le_of_le_one_left (by positivity : 0 ≤ (y:ℝ)^(c₀-1)) hr).trans_eq ?_
      rw [show c₀-1 = (-0.950:ℝ) by norm_num [c₀]]
    · refine le_trans ?_ (le_add_of_nonneg_right (earlyAt_nn _ _ _ _))
      have hh : e (-κ₀*((n:ℝ)-1)) ≤ lateFactor j := by
        apply e_mono
        unfold κ₀
        linarith only [ha]
      rw [he,mul_assoc,mul_comm ((y:ℝ)^(c₀-1))]
      exact mul_le_mul_of_nonneg_right hh (mul_nonneg (k.delta_nn _ _ ho hu) (by positivity))
  · rw [mul_zero]
    exact add_nonneg h₀ (earlyAt_nn _ _ _ _)

end Rule
end Kernel

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

def invoice (θ : ℝ) (y : ℕ) :=
  (t.policy 1).initial θ y + t.a₁.stage first θ y +
    t.a₂.stage second θ y + t.a₃.stage third θ y

theorem parts (ht : 1≤θ) (y : ℕ) :
    (t.policy 1).initial θ y ≤ t.invoice θ y ∧
    t.a₁.stage first θ y ≤ t.invoice θ y ∧
    t.a₂.stage second θ y ≤ t.invoice θ y ∧
    t.a₃.stage third θ y ≤ t.invoice θ y := by
  have h₀ := (t.policy 1).initial_nn ht y
  have h₁ := t.a₁.stage_nn first ht y
  have h₂ := t.a₂.stage_nn second ht y
  have h₃ := t.a₃.stage_nn third ht y
  unfold invoice
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₀,h₁,h₂,h₃]

theorem invoice_nn (ht : 1≤θ) (y : ℕ) : 0 ≤ t.invoice θ y :=
  ((t.policy 1).initial_nn ht y).trans (t.parts ht y).1

theorem same {m : ℕ} (ha : n<44346 ↔ m<44346) (hb : n<74727 ↔ m<74727)
    (hc : n<99308 ↔ m<99308) : phase n=phase m ∧ t.policy n=t.policy m := by
  have hd : 99308≤n ↔ 99308≤m := by omega
  have h₁ : phase n=phase m := by simp only [phase,ha,hb,hc]
  have h₂ : t.profile n=t.profile m := by
    funext x j
    simp only [profile,ha,hb,hc]
  exact ⟨h₁,by simp only [policy,h₁,h₂,hd]⟩

theorem later (hn : 44346≤n) :
    (phase n=first ∧ t.policy n=t.policy 44346) ∨
    (phase n=second ∧ t.policy n=t.policy 74727) ∨
    (phase n=third ∧ t.policy n=t.policy 99308) := by
  by_cases h₁ : n<74727
  · exact Or.inl (t.same (m:=44346) (by omega) (by omega) (by omega))
  by_cases h₂ : n<99308
  · exact Or.inr (Or.inl (t.same (m:=74727) (by omega) (by omega) (by omega)))
  · exact Or.inr (Or.inr (t.same (m:=99308) (by omega) (by omega) (by omega)))

theorem running_fee (ht : 1≤θ) (hn : 44346≤n) (y : ℕ) :
    (t.policy n).running (phase n) θ y ≤ t.invoice θ y := by
  obtain ⟨_,h₁,h₂,h₃⟩ := t.parts ht y
  rcases t.later hn with ⟨hw,hp⟩|⟨hw,hp⟩|⟨hw,hp⟩ <;> rw [hw,hp]
  · exact (t.a₁.stage_covers first ht y).1.trans h₁
  · exact (t.a₂.stage_covers second ht y).1.trans h₂
  · exact (t.a₃.stage_covers third ht y).1.trans h₃

theorem trit_fee (ht : 1≤θ) (h : Live θ n y) :
    t.trit θ n y ≤ t.invoice θ y := by
  have ho := h.spec.2.2.1
  have hu := h.spec.2.2.2.1
  have hy := h.spec.2.1.2
  by_cases hn : n<44346
  · obtain ⟨hw,hp⟩ := t.same (n:=n) (m:=1) (by omega) (by omega) (by omega)
    rw [trit,first_rate hn h.spec.1,hw,hp]
    exact ((t.a₀.initial_ticks t.fit.1 rfl ht h (index n) hn).trans
      (le_add_of_nonneg_right (firstFast_nn θ y))).trans (t.parts ht y).1
  · refine le_trans ?_ (((t.policy n).running_covers (phase n) ht y).1.trans
      (t.running_fee ht (not_lt.mp hn) y))
    rw [trit,rate,ite_eq_right hn]
    rcases t.later (not_lt.mp hn) with ⟨hw,hp⟩|⟨hw,hp⟩|⟨hw,hp⟩ <;> rw [hw,hp]
    · exact Kernel.ticks_later t.a₁ t.fit.2.1 _ ht hy ho hu _
    · exact Kernel.ticks_later t.a₂ t.fit.2.2.1 _ ht hy ho hu _
    · exact Kernel.ticks_later t.a₃ t.fit.2.2.2 _ ht hy ho hu _

#print axioms trit_fee

end Tables

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

theorem exchange_fee (q : t.Comparisons) (ht : 1≤θ) (he : eligible θ (collatzAccel y) y)
    (hn : date θ (collatzAccel y)=n) (hi : inside θ y) (hc : changeAt (n+1)) :
    t.loss θ y ≤ t.invoice θ y := by
  obtain ⟨_,h₁,h₂,h₃⟩ := t.parts ht y
  have hy : n=44345 ∨ n=74726 ∨ n=99307 := by unfold changeAt at hc;omega
  by_cases hs : saved (n+1) y
  · rcases hy with rfl|rfl|rfl
    · exact (t.retained q ht he hn hc hi hs t.a₁ t.fit.2.1 first_ok).trans
        ((t.a₁.stage_covers first ht y).2.2.trans h₁)
    · exact (t.retained q ht he hn hc hi hs t.a₂ t.fit.2.2.1 second_ok).trans
        ((t.a₂.stage_covers second ht y).2.2.trans h₂)
    · exact (t.retained q ht he hn hc hi hs t.a₃ t.fit.2.2.2 third_ok).trans
        ((t.a₃.stage_covers third ht y).2.2.trans h₃)
  · refine (t.discarded he hn hc hs).trans ?_
    rcases hy with rfl|rfl|rfl
    · exact (t.a₁.stage_covers first ht y).2.1.trans h₁
    · exact (t.a₂.stage_covers second ht y).2.1.trans h₂
    · exact (t.a₃.stage_covers third ht y).2.1.trans h₃

theorem outside_low (ht : 1≤θ ∧ θ≤3) (he : eligible θ (collatzAccel y) y)
    (hn : date θ (collatzAccel y)=n) (hl : (y:ℝ)<lowMark θ) :
    t.loss θ y ≤ t.invoice θ y := by
  by_cases hp : n<44346
  · exact (t.low_free ht he hl (hn.trans_lt hp)).trans (t.invoice_nn ht.1 y)
  have h₁ := (eligible_parent he).1
  rw [hn] at h₁
  have hy := he.2.2.1.pos
  refine ((t.pay_le he).trans (t.incoming_le he hn)).trans ?_
  refine le_trans ?_ (((t.policy n).running_covers (phase n) ht.1 y).2.1.trans
    (t.running_fee ht.1 (not_lt.mp hp) y))
  rw [earlyExit,parcel,ite_eq_left (And.intro hy (hl.le.trans (lowMark_bounds ht).2)),full,
    Real.rpow_sub_one (by exact_mod_cast hy.ne' : (y:ℝ)≠0)]
  exact mul_le_mul_of_nonneg_right (continuation h₁) (by positivity)

theorem outside_high (ht : 1≤θ ∧ θ≤3) (he : eligible θ (collatzAccel y) y)
    (hn : date θ (collatzAccel y)=n) (hy : top ≤ y) (hs : signed U θ y ≤ 0) :
    t.loss θ y ≤ t.invoice θ y := by
  by_cases hm : mature n (collatzAccel y)
  · have hb : booked θ y := ⟨hy,by rw [hn];exact hm⟩
    exact (t.expired hs (ite_eq_left hb)).trans (t.invoice_nn ht.1 y)
  have h := (eligible_parent he).1
  have h₁ := he.2.2
  rw [hn] at h h₁
  refine ((t.pay_le he).trans (t.incoming_le he hn)).trans ?_
  by_cases hp : n<44346
  · have hh : firstFast θ y ≤ (t.policy 1).initial θ y :=
      le_add_of_nonneg_left (add_nonneg ((t.policy 1).opening_nn ht.1 y) (firstEarly_nn _ _))
    refine le_trans ?_ (hh.trans (t.parts ht.1 y).1)
    rw [mature,ite_eq_left hp] at hm
    have hz : ((n+1:ℕ):ℝ) ≤ 0.9473*14233-200 := by
      rw [Nat.cast_add,Nat.cast_one];exact (not_le.mp hm).le
    refine le_trans ?_ (earlyAt_ge (beyond ht h h₁ hy) (by omega) hz (real_high hy))
    have hw : price n (collatzAccel y)/e (phase n).κ ≤ 1 := by
      refine (continuation h).trans ?_
      rw [phase,ite_eq_left hp]
      norm_num [primaryRow,e]
    refine (mul_le_of_le_one_left (by positivity : 0 ≤ (y:ℝ)^((phase n).c-1)) hw).trans_eq ?_
    rw [phase,ite_eq_left hp,show primaryRow.c-1 = (-0.950:ℝ) by norm_num [primaryRow,c₀]]
  · exact (fast_charge ht h h₁ hy hm (not_lt.mp hp) (later_ok (not_lt.mp hp))).trans
      (((t.policy n).running_covers (phase n) ht.1 y).2.2.trans (t.running_fee ht.1 (not_lt.mp hp) y))

/-- Every local debit is covered at its physical site. The two lower-profile
comparisons are the only inputs beyond the four checked profile tables. -/
theorem invoiced (q : t.Comparisons) (ht : 1≤θ ∧ θ≤3) (y : ℕ) :
    t.loss θ y ≤ t.invoice θ y := by
  by_cases hs : 0 < signed U θ y
  · exact (t.seed_bill ht hs).trans (t.trit_fee ht.1 (t.first_positive hs).1)
  by_cases he : eligible θ (collatzAccel y) y
  · let m := date θ (collatzAccel y)
    have hn : date θ (collatzAccel y)=m := rfl
    by_cases hy : top ≤ y
    · exact t.outside_high ht he hn hy (not_lt.mp hs)
    by_cases hl : (y:ℝ)<lowMark θ
    · exact t.outside_low ht he hn hl
    have hi : inside θ y := ⟨not_lt.mp hl,not_le.mp hy⟩
    by_cases hc : changeAt (m+1)
    · exact t.exchange_fee q ht.1 he hn hi hc
    have hk : saved (m+1) y :=
      ⟨fun h => (hc (Or.inl h)).elim,fun h => (hc (Or.inr (Or.inl h))).elim,
       fun h => (hc (Or.inr (Or.inr h))).elim⟩
    exact (t.regular_bill ht.1 he hn hc hi).trans
      (t.trit_fee ht.1 (Live.child (eligible_parent he).1 he.2.2 hi hk))
  · have hi : t.internal θ y=0 := by simp [internal,received,he]
    exact (t.expired (not_lt.mp hs) hi).trans (t.invoice_nn ht.1 y)

#print axioms exchange_fee
#print axioms invoiced

end Tables

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
