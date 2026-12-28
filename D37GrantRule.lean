module
public import D37GrantRaw

/-! A secondary profile with a slightly wider integer rounding allowance.
The one-step constants and all raw limits are unchanged. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Batch PredictJet
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

def rule : Config := { second with peak := 740835761 }
def stride := 177147

def rowCheck (W : Nat → Nat) (x y : Nat) :=
  let u := rule.L * band (get stride W x 3) 0
  let d := y - repeatOnes N
  x%3 == 0 || (leAll N (repeatOnes N) y && caps N 33 y &&
    judge K rule.peak u (band d 0) (band d 1) (band d 2))

def pass (W : Nat → Nat) : Nat → Nat → Nat × Bool
  | 0, x => (pre rule stride W 19 x,true)
  | t+1, x =>
    let prev := pass W t (jump stride x)
    let y := next rule stride W x prev.1
    (y,prev.2 && rowCheck W x y)

theorem lower_peak :
    2^1881 * rule.peak^15625 ≤ (3*R)^15625 := by decide +kernel

theorem max_peak :
    (3*R)^15625 < 2^1881 * (rule.peak+1)^15625 := by decide +kernel

#print axioms lower_peak
#print axioms max_peak
end CollatzLocal.Frugal.Gain
end
