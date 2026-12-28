module
public import PlusKernel

/-!
# Transfer data for a thirteen-credit inverse tree

The prices and the exponent are parameters. The two side prices may
be used only with positive credit. Each tree chooses a single natural
weight at every residue and credit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

structure Prices (m n : Nat) where
  a : Nat
  b : Nat
  d : Nat
  small : a ≤ 536870912 ∧ b ≤ 536870912 ∧ d ≤ 536870912
  rise : a^n * 4^m ≤ 268435456^n
  one : b^n * 4^m ≤ 268435456^n * 3^m
  two : d^n * 2^m ≤ 268435456^n * 3^m

def nine : Prices 9 10 where
  a := 77087841
  b := 207202511
  d := 386653558
  small := by decide +kernel
  rise := by decide +kernel
  one := by decide +kernel
  two := by decide +kernel

variable {m n : Nat}

def row (p : Prices m n) (w : Nat → Nat → Nat) (c i : Nat) : Prop :=
  268435456 * w c (3*i) ≤
    p.a * w (min 13 (c+2)) (12*i+1) ∧
  268435456 * w c (3*i+1) ≤
    p.a * w (min 13 (c+2)) (12*i+5) +
    (if c = 0 then 0 else p.b * w c (4*i+1)) ∧
  268435456 * w c (3*i+2) ≤
    p.a * w (min 13 (c+2)) (12*i+9) +
    (if c = 0 then 0 else p.d * w (c-1) (2*i+1))

structure Table (p : Prices m n) (w : Nat → Nat → Nat) (factor : Nat) : Prop where
  tip : 0 < w 1 5
  bound : ∀ c i, c ≤ 13 → w c i ≤ factor * w 1 5
  rows : ∀ c i, c ≤ 13 → row p w c i

def Certificate (p : Prices m n) (factor : Nat) : Prop := ∃ w, Table p w factor

#print axioms nine
#print axioms Certificate
end CollatzLocal.Narrow.RangePlus
end
