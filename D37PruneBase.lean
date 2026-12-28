module

public import D37SourceBase
public import D37StageBase

/-! The pruning step uses a physical crossing family and one profile inequality. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prune

open Finset CollatzPosDens.Level.FixedTime
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 500000

structure Supply (B S : Finset ℕ) : Prop where
  source : ∀ x ∈ S, 2^14233 ≤ x ∧ x < 2^14233 * 2^41 ∧ Odd x ∧
    ∃ i ≤ 135920, collatzAccel^[i] x = 1
  unit : ∀ x ∈ S, x % 3 ≠ 0
  last : LastHigh S 14233
  price : 1 ≤ (2 : ℚ)^708 * mass S
  rotation : ∀ x ∈ S, ∃ p ≤ 5, (2^p*x)%3^8972 ∉ B

def ApertureBound : Prop :=
  ∀ (S : Finset ℕ) (r : ℕ), (∀ x ∈ S, Odd x) →
    (∀ x ∈ S, 2^14233 ≤ x ∧ x < 2^14274) → LastHigh S 14233 →
    (∑ x ∈ S with x % 3^8972 = r, (1 : ℝ) / x * ((x:ℝ)/(2:ℝ)^14233)^((1:ℝ)/20)) ≤
      (190476 : ℝ) / 10^6 / (3:ℝ)^8972

def transfer (V : ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ range 42, if (2^(i+1)*x)%3=1 then
    ((3:ℝ)/2^(i+1))^((19:ℝ)/20) * V ((2^(i+1)*x-1)/3) else 0

structure OneLift (V : ℕ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ V x
  upper : ∀ x, V x ≤ 1
  zero : ∀ x, x%3 = 0 → V x = 0
  one : ∀ x, x%3 = 1 → V x ≤ (2:ℝ)^(-(19/20:ℝ))
  step : ∀ x, x%3 ≠ 0 → V x ≤ (1067:ℝ)/1000 * transfer V x

def Envelope (S : Finset ℕ) (v : ℕ → ℝ) : Prop :=
  ∃ V : ℕ → ℝ, OneLift V ∧ ∀ x ∈ S, v x ≤ max (V x) (1/64)

/-- A single term of the 16th moment bounds the cost of the corresponding lift. -/
theorem single {V L α : ℝ} (hv : 0 ≤ V) (hl : 0 < L)
    (ha : 1/160 ≤ α) (h : ((2:ℝ)^α * V / L)^16 ≤ 3) :
    V ≤ (1067:ℝ)/1000 * L := by
  have hin : 3 ≤ ((2:ℝ)^(1/160:ℝ) * (1067 / 1000))^16 := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (10:ℕ) ≠ 0)).mp
    rw [← pow_mul, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h₁ := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (16:ℕ) ≠ 0)).mp (h.trans hin)
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (by norm_num))
  rw [div_le_iff₀ hl, mul_assoc] at h₃
  exact le_of_mul_le_mul_left h₃ (by positivity)

#print axioms single
#print axioms Supply.price
end
end CollatzLocal.Narrow.DensityRoute.Port.Prune
end
