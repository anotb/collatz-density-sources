module

public import Level.Five.GateNarrowTreeBits

/-!
# Changing the exponent of a packed inverse-tree bound

Every entry in one packet has the same low residues. One small
integer can therefore rescale all its entries before comparison.
The scaled rows are tested directly, including all top lifts.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack

def factor (s : Nat → Nat → Nat) (c i : Nat) := min 122000 (s c i)

def scaledPick (n r k : Nat) (p s : Nat → Nat → Nat) (c h a b : Nat) :=
  factor s c ((a*h+b)%r) * pick n r k (p c) h a b

def test (n r k : Nat) (p s : Nat → Nat → Nat) (c h : Nat) : Bool :=
  let f := scaledPick n r k p s c h
  let g := scaledPick n r k p s (min 13 (c+2)) h
  compareAll n (262144 * f 3 0) (79522 * g 12 1) &&
  compareAll n (262144 * f 3 1) (79522 * g 12 5 +
    (if c = 0 then 0 else 204660) * f 4 1) &&
  compareAll n (262144 * f 3 2) (79522 * g 12 9 +
    (if c = 0 then 0 else 371586) * scaledPick n r k p s (c-1) h 2 1)

def row (w : Nat → Nat → Nat) (c i : Nat) : Prop :=
  262144 * w c (3*i) ≤ 79522 * w (min 13 (c+2)) (12*i+1) ∧
  262144 * w c (3*i+1) ≤ 79522 * w (min 13 (c+2)) (12*i+5) +
    (if c = 0 then 0 else 204660 * w c (4*i+1)) ∧
  262144 * w c (3*i+2) ≤ 79522 * w (min 13 (c+2)) (12*i+9) +
    (if c = 0 then 0 else 371586 * w (c-1) (2*i+1))

structure Table (w : Nat → Nat → Nat) : Prop where
  tip : 0 < w 1 5
  bound : ∀ c i, c ≤ 13 → w c i ≤ 64 * w 1 5
  rows : ∀ c i, c ≤ 13 → row w c i

def Certificate : Prop := ∃ w, Table w

theorem prices :
    (79522 : Nat)^43 * 4^37 ≤ 262144^43 ∧
    (204660 : Nat)^43 * 4^37 ≤ 262144^43 * 3^37 ∧
    (371586 : Nat)^43 * 2^37 ≤ 262144^43 * 3^37 := by
  decide +kernel

#print axioms test
#print axioms prices
end CollatzLocal.Narrow.Renew
end
