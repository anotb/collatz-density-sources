module
public import D37FrugalJudgeRaw

/-! Affine permutations in the top eight trits. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Batch

def N := 6561
def K := 2187
def spread (t k : Nat) : Nat :=
  (bound (2^k)-1) * ((bound (t*8192)-1) / (bound (t*(2*2^k))-1))

def collect (t : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let y := collect t k x
    let m := spread t k
    (y &&& m) ||| ((y >>> (64*((t-1)*2^k))) &&& (m <<< (64*2^k)))

def timesFive (x : Nat) : Nat :=
  let a := x + (x <<< (64*N))
  let b := a + (a <<< (64*(N+N)))
  x + (b <<< (64*N))

def pull (t c x : Nat) : Nat :=
  let v := timesFive x >>> (64*(c%N))
  collect t 13 v &&& (bound N-1)

def band (x j : Nat) := (x >>> (64*(j*K))) &&& (bound K-1)
def shrink (x : Nat) := PredictJet.slice N 34 28 x

theorem pulled : pull 4 1 0 = 0 := by decide +kernel
#print axioms pulled
end CollatzLocal.Frugal
end
