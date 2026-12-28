module
public import Level.Five.GateBatchProof

/-! A descent certificate can use packed packets and single unbounded lanes.
Keeping the latter separate avoids any upper bound on an exceptional trajectory. -/

@[expose] public section
namespace CollatzLocal.LowCheck

def step (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1) / 2

def trail (x s j : Nat) : Nat → Bool
  | 0 => true
  | t+1 =>
    let next := j + x%2
    Nat.blt (27*(s+1)) (43*next) && trail (step x) (s+1) next t

def tally (t M x : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => tally t M x q + if trail (x+M*q) 0 0 t then 1 else 0

inductive Span (k t M q : Nat) : Nat → Nat → Nat → Nat → Prop
  | packet {a b n r} (v : Batch.Verified k t M q a b n r) : Span k t M q a b n r
  | one {a b x r} (hl : a ≤ x) (hu : x < b) (h : trail x 0 0 k = true)
      (e : tally t M x q = r) : Span k t M q a b 1 r
  | join {a b c n m r s} (v : Span k t M q a b n r) (w : Span k t M q b c m s) :
      Span k t M q a c (n+m) (r+s)

#print axioms Span.join

end CollatzLocal.LowCheck
end
