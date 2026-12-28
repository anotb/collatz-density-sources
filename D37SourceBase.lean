module
public import DensityCarry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The exact output required of the four-stage construction at height 14233. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source
open Finset CollatzPosDens.Level.FixedTime
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

structure Crossings (S : Finset ℕ) (pay v : ℕ → ℝ) : Prop where
  net : (212823458 : ℝ) / 10^12 ≤ ∑ x ∈ S, pay x
  nonneg : ∀ x ∈ S, 0 ≤ pay x
  point : ∀ x ∈ S, pay x ≤ (2:ℝ) ^ ((69150458199:ℝ)/10^8) / x
  overshoot : ∀ x ∈ S, pay x ≤
    (2:ℝ)^((69150458199:ℝ)/10^8-41/20) / x *
      ((x:ℝ) / (2:ℝ)^14233)^((1:ℝ)/20) * v x
  odd : ∀ x ∈ S, Odd x
  unit : ∀ x ∈ S, x % 3 ≠ 0
  height : ∀ x ∈ S, 2^14233 ≤ x ∧ x < 2^14274
  last : LastHigh S 14233
  age : ∀ x ∈ S, ∃ j ≤ 135920, collatzAccel^[j] x = 1

#print axioms Crossings.net

end
end CollatzLocal.Narrow.DensityRoute.Port.Source
end
