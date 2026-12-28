module
public import D37FrugalPullRaw

/-! Single-copy binary/quarter transpositions for the 6561-lane profile sweep. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gather.Fast
open Batch

def snip (h x : Nat) := x &&& (bound h - 1)
def dropL (h x : Nat) := x >>> (64*h)
def join (h x y : Nat) := snip h x + (y <<< (64*h))
def rotate (c x : Nat) :=
  let r := c%N
  if r=0 then x else snip N (dropL r (x + (x <<< (64*N))))

def stencil (d h n : Nat) : Nat :=
  let stripe := (bound ((2*d*h)*n)-1) / (bound (2*d*h)-1)
  let lo := (stripe <<< (64*(2*h))) - (stripe <<< (64*h))
  if d=4 then lo + (lo <<< (64*(2*h))) else lo

def mulSwap (d h n x : Nat) :=
  let b := 64*((d-1)*h)
  let delta := ((x >>> b) ^^^ x) &&& stencil d h n
  x ^^^ (delta * ((1 <<< b) + 1))

def deuce : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => mulSwap 2 (2^k) (2^(11-k)) (deuce k x)

def mulQuad : Nat → Nat → Nat
  | 0, x => x
  | k+1, x =>
    let h := 4^k
    let y := mulSwap 4 h (2^(10-2*k)) (mulQuad k x)
    mulSwap 4 (2*h) (2^(9-2*k)) y

def merge (x : Nat) :=
  join 1024 x (join 617 (dropL 4096 x) (join 1024 (dropL 3072 x)
    (join 616 (dropL 7168 x) (join 1024 (dropL 2048 x) (join 616 (dropL 6144 x)
      (join 1024 (dropL 1024 x) (snip 616 (dropL 5120 x))))))))

def byTwo (x : Nat) :=
  let y := deuce 12 x
  join 3281 y (snip 3280 (dropL 4096 y))

def byFour (x : Nat) := merge (mulQuad 5 x)

def triple (x : Nat) := snip K (collect 3 12 x)
def pullK (c x : Nat) := triple (rotate c x)

def byThree (x : Nat) :=
  let z := triple x
  z + ((z + (z <<< (64*K))) <<< (64*K))

def pull (t c x : Nat) :=
  let y := rotate c x
  if t=4 then byFour y else if t=2 then byTwo y else if t=3 then byThree y else y

theorem identity (x : Nat) : pull 1 0 x = x := by rfl
#print axioms identity
end CollatzLocal.Frugal.Gather.Fast
end
