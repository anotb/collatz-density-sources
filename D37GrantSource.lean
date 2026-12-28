module
public import D37GrantWalk
public import D37GrantDozen
public import D37FrugalSheet
public import D37RelayFlow
import Mathlib.Tactic.NormNum

/-! The proposed price is admissible at the full rate of the one-table argument. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Source.Contact.Secondary
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option exponentiation.threshold 500000

theorem price : Rate rule (189/200) α := by
  refine ⟨secondRate.nonneg,secondRate.Lpos,secondRate.A,secondRate.B,secondRate.G,?_⟩
  change ((2:ℝ)^α * R/R)^16 * (rule.peak:ℝ) ≤ 3*R
  rw [mul_div_cancel_right₀ _ Rpos.ne']
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (15625:ℕ) ≠ 0)).mp
  rw [mul_pow,← pow_mul, ← Real.rpow_mul_natCast (by norm_num),
    show α * ((16 * 15625:ℕ):ℝ) = ((1881:ℕ):ℝ) by norm_num [α],Real.rpow_natCast]
  exact_mod_cast lower_peak

def Ledger (W : ℕ → ℕ) : Prop :=
  (∀ i < stride, i % 3 ≠ 0 → size rule (W i) = true) ∧
  (rule.total ≤ cash W 0 stride) ∧ Section rule stride W 0 (3*stride)

theorem pages {W : ℕ → ℕ} (h : ∀ i < stride, i % 3 ≠ 0 → size rule (W i) = true) :
    Pages rule stride W := ⟨suitable,rfl,by decide,by decide,h⟩

theorem table_of {W : ℕ → ℕ} (h : Ledger W) : Table := by
  let p := pages h.1
  exact table_flexible (p.checked (w:=12) (by decide) h.2.2)
    (p.total h.2.1) price (by decide) (by decide) (by decide)

theorem first_pass : Section rule stride Dozen.entries 0 12 :=
  segment (pages (fun i _ _ => Dozen.fits i)) 12 0 Dozen.closed

#print axioms price
#print axioms table_of
#print axioms first_pass
end CollatzLocal.Frugal.Gain
end
