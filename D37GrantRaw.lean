module
public import D37FrugalOrbitRaw

/-! The upper price follows the product of the selected rational factors.
The same binary decisions update all the lanes in a page. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Batch PredictJet
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4000000

def upperBase := 289406976
def upperCost := 1 + upperBase^16 / R^15
def loss (k : Nat) := 2^32 - (1 + (2^k)^16 * 2^32 / (2^k+1)^16)

def bump (k x : Nat) := (x+(2^k-1))/2^k
def down (k c : Nat) := c - loss k*c/2^32

def scalar (den : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | i+1, x, c =>
    let k := 22-i
    let y := x + bump k x
    if y ≤ den then scalar den i y (down k c) else scalar den i x c

def cost (x d : Nat) := scalar (upperBase*d) 23 (x+d-1) upperCost

def upper (n den : Nat) : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | i+1, x, c =>
    let k := 22-i
    let u := slice n (63-k) k (x+(2^k-1)*repeatOnes n)
    let b := (base-1)*flags n den (x+u)
    upper n den i (x + (b &&& u)) (c - (b &&& slice n 32 32 (loss k*c)))

def test (n x d : Nat) := upper n (upperBase*d) 23 (x+d-repeatOnes n) (upperCost*repeatOnes n)

def judge (n bound x d e f : Nat) : Bool :=
    leAll n (x+d-repeatOnes n) (upperBase*d) &&
    leAll n (x+e-repeatOnes n) (upperBase*e) &&
    leAll n (x+f-repeatOnes n) (upperBase*f) &&
    leAll n (test n x d + test n x e + test n x f + 135*repeatOnes n) (bound*repeatOnes n)

theorem initial : upperCost < 2^30 := by decide +kernel
#print axioms initial
end CollatzLocal.Frugal.Gain
end
