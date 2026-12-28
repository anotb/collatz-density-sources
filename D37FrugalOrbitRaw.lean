module
public import D37FrugalPullRaw

/-! A consecutive group of tested addresses along the map x ↦ 4x+1.
Each row contains all lifts in the top eight trits. -/
@[expose] public section
namespace CollatzLocal.Frugal
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (Config)
open Batch PredictJet

def expand (s : Nat) (W : Nat → Nat) (z : Nat) :=
  ((W (z%s)) >>> (64*(z/s))) % base

def size (c : Config) (w : Nat) :=
  caps N 34 w && leAll N (c.vf * repeatOnes N) w && leAll N w (c.vmax * repeatOnes N)

def get (s : Nat) (W : Nat → Nat) (z t : Nat) := pull t (z/s) (W (z%s))
def read (c : Config) (s : Nat) (W : Nat → Nat) (z t : Nat) :=
  if z%3 = 0 then shrink (c.a * pull t 0 (get s W (4*z+1) 4))
  else get s W z t

def num (c : Config) (s : Nat) (W : Nat → Nat) (x : Nat) :=
  if x%3 = 1 then c.g * read c s W (4*(x/3)+1) 4
  else if x%3 = 2 then c.b * read c s W (2*(x/3)+1) 2
  else 0

def jump (s x : Nat) := (4*x+1)%(3*s)
def next (c : Config) (s : Nat) (W : Nat → Nat) (x y : Nat) :=
  shrink (num c s W x + c.a * pull 4 ((4*x+1)/(3*s)) y)

def rowTest (c : Config) (s : Nat) (W : Nat → Nat) (x y : Nat) :=
  let u := c.L * band (get s W x 3) 0
  let d := y - repeatOnes N
  x%3 == 0 || (leAll N (repeatOnes N) y &&
    judge K c.peak u (band d 0) (band d 1) (band d 2))

def pre (c : Config) (s : Nat) (W : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => next c s W x (pre c s W t (jump s x))

def sweep (c : Config) (s : Nat) (W : Nat → Nat) : Nat → Nat → Nat × Bool
  | 0, x => (pre c s W 19 x,true)
  | t+1, x =>
    let prev := sweep c s W t (jump s x)
    let y := next c s W x prev.1
    (y,prev.2 && rowTest c s W x y)

theorem skip (c : Config) (s : Nat) (W : Nat → Nat) (y : Nat) :
    rowTest c s W 0 y = true := by rfl
#print axioms skip
end CollatzLocal.Frugal
end
