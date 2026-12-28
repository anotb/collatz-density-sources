module
public import D37GrantPackRaw
public import D37FrugalSheetRaw

/-! Each file stores all 81 columns of one lower residue. Its total
and bounds are checked before the columns enter the pressure comparison. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain.Books
open Batch
set_option maxHeartbeats 7200000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4000000

abbrev Bank := Nat → Nat → Nat
def grid (B : Bank) (q : Nat) := B (q%2187) (q/2187)
def within (W : Nat → Nat) : Nat → Bool
  | 0 => true
  | j+1 => within W j && size rule (W j)
def chips (W : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => chips W j + W j % (base-1)
def tested (W : Nat → Nat) (amount : Nat) : Prop :=
  within W 81 = true ∧ chips W 81 = amount

def good (B : Bank) (i : Nat) : Prop :=
  i%3 ≠ 0 → within (B i) 81 = true

def money (B : Bank) (i : Nat) :=
  if i%3 = 0 then 0 else chips (B i) 81

def total (B : Bank) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total B a n + money B (a+n)

def Receipt (B : Bank) (a n v : Nat) : Prop :=
  (∀ i, a ≤ i → i < a+n → good B i) ∧ total B a n = v

def Sheet (B : Bank) (x s j k : Nat) : Prop :=
  ∀ i, j ≤ i → i < j+k → Stack.invoice (grid B) s (x+6561*i) = true

variable {B : Bank} {a n v m w x s j : Nat}

theorem zero (B : Bank) (i : Nat) (h : i%3 = 0) : Receipt B i 1 0 := by
  constructor
  · intro l h₁ h₂
    have : l = i := by omega
    subst l
    exact fun hn => False.elim (hn h)
  · simp [total,money,h]

theorem one {F : Nat → Nat} (B : Bank) (i : Nat) (hi : i%3 ≠ 0)
    (hp : B i = F) (h : tested F v) : Receipt B i 1 v := by
  constructor
  · intro l h₁ h₂
    have : l = i := by omega
    subst l
    intro _
    rw [hp]
    exact h.1
  · simp [total,money,hi,hp,h.2]

theorem total_join (B : Bank) (a n m : Nat) :
    total B a (n+m) = total B a n + total B (a+n) m := by
  induction m with
  | zero => simp [total]
  | succ k ih =>
    rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc, Nat.add_assoc a]

theorem Receipt.join (l : Receipt B a n v) (r : Receipt B (a+n) m w) :
    Receipt B a (n+m) (v+w) := by
  constructor
  · intro i hi ht
    by_cases h : i<a+n
    · exact l.1 i hi h
    exact r.1 i (by omega) (by omega)
  · rw [total_join,l.2,r.2]

theorem single (B : Bank) (x s j : Nat)
    (h : Stack.invoice (grid B) s (x+6561*j) = true) : Sheet B x s j 1 := by
  intro i hi ht
  have : i = j := by omega
  exact this.symm ▸ h

theorem Sheet.join (l : Sheet B x s j n) (r : Sheet B x s (j+n) m) :
    Sheet B x s j (n+m) := by
  intro i hi ht
  by_cases h : i<j+n
  · exact l i hi h
  exact r i (by omega) (by omega)

#print axioms zero
#print axioms one
#print axioms Receipt.join
#print axioms Sheet.join
end CollatzLocal.Frugal.Gain.Books
end
