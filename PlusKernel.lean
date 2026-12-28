module
public import Level.Five.GateNarrowTreeBits

/-! A parent row and a lower envelope on the three upper lifts.
The envelope is verified against every lift within the same packet check. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Pack

def packet (n v : Nat) : Nat :=
  v + ((v >>> 32) <<< (64*((n+1)/2)))

def test (n r k a b d : Nat) (w v l m : Nat → Nat) (h : Nat) : Bool :=
  let f := fun z => clean n (w (3*h+z))
  let g := fun z => pick n (3*r) k v (3*h+z) 4 1
  let i := pick n r k l h
  compareAll n (i 3 0) (f 0) &&
  compareAll n (i 3 1) (f 1) &&
  compareAll n (i 3 2) (f 2) &&
  compareAll n (268435456 * f 0) (a * g 0) &&
  compareAll n (268435456 * f 1) (a * g 1 + b * i 4 1) &&
  compareAll n (268435456 * f 2) (a * g 2 + d * pick n r k m h 2 1)

#print axioms test
end CollatzLocal.Narrow.RangePlus
end
