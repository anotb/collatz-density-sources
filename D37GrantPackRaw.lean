module
public import D37GrantRule
public import D37GatherFastRaw

/-! Read the data in orbit order. Concatenate consecutive nonzero digit
columns before checking the three price comparisons. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain.Stack
open Batch PredictJet
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

def fetch (W : Nat → Nat) (z t : Nat) :=
  Gather.Fast.pull t (z/stride) (W (z%stride))

def take (W : Nat → Nat) (z t : Nat) :=
  if z%3 = 0 then shrink (rule.a * Gather.Fast.pull t 0 (fetch W (4*z+1) 4))
  else fetch W z t

def value (W : Nat → Nat) (x : Nat) :=
  if x%3 = 1 then rule.g * take W (4*(x/3)+1) 4
  else if x%3 = 2 then rule.b * take W (2*(x/3)+1) 2
  else 0

def step (W : Nat → Nat) (x y : Nat) :=
  shrink (value W x + rule.a * Gather.Fast.pull 4 ((4*x+1)/(3*stride)) y)

def baseLine (W : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => step W x (baseLine W t (jump stride x))

structure BatchState where
  endPage : Nat
  ok : Bool
  length : Nat
  u : Nat
  d : Nat
  e : Nat
  f : Nat

def push (h j : Nat) := h + (j <<< 139968)

def add (W : Nat → Nat) (x : Nat) (r : BatchState) :=
  let y := step W x r.endPage
  if x%3 = 0 then {r with endPage := y} else
    let u := rule.L * Gather.Fast.pullK (x/stride) (W (x%stride))
    let d := y - repeatOnes N
    { endPage := y
      ok := r.ok && leAll N (repeatOnes N) y && caps N 33 y
      length := K+r.length
      u := push u r.u
      d := push (band d 0) r.d
      e := push (band d 1) r.e
      f := push (band d 2) r.f : BatchState }

def rows (W : Nat → Nat) (tail : Nat) : Nat → Nat → BatchState
  | 0, _ => ⟨tail,true,0,0,0,0,0⟩
  | t+1, x => add W x (rows W tail t (jump stride x))

def verify (r : BatchState) := r.ok && judge r.length rule.peak r.u r.d r.e r.f

def advance : Nat → Nat → Nat
  | 0, x => x
  | i+1, x => advance i (jump stride x)

def invoice (W : Nat → Nat) (t x : Nat) :=
  verify (rows W (baseLine W 19 (advance t x)) t x)

theorem first (x : Nat) : advance 1 x = jump stride x := rfl
#print axioms first
end CollatzLocal.Frugal.Gain.Stack
end
