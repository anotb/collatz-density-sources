module

/-! Integer row tests for the unrestricted inverse profiles. Each table is
read in natural child coordinates. Multiples of three are inferred. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile

structure Config where
  n : Nat
  vf : Nat
  vmax : Nat
  L : Nat
  a : Nat
  b : Nat
  g : Nat
  peak : Nat
  total : Nat

def R : Nat := 268435456
def primary : Config :=
  ⟨3486784401, 211176, 1140162560, R, 71925499, 394572283, 204243422,
      749566597, 4727783172326704⟩
def second : Config :=
  ⟨1162261467, 443880, 1525743616, R, 72425780, 393773166, 204537419,
      740828973, 3152037862702040⟩
def third : Config :=
  ⟨387420489, 2012002, 4294967296, 270259484, 73132026, 392657122, 204949726,
      805126435, 4476631420799276⟩

def raw (c : Config) (T : Nat → Nat) (z : Nat) : Nat := T (z % c.n)

def readLower (c : Config) (T : Nat → Nat) (z : Nat) : Nat :=
  if z % 3 = 0 then c.a * raw c T (4*z+1) / R else raw c T z

def numerator (c : Config) (T : Nat → Nat) (z : Nat) : Nat :=
  if z % 3 = 1 then c.g * readLower c T (4*(z/3)+1)
  else if z % 3 = 2 then c.b * readLower c T (2*(z/3)+1)
  else 0

def den (c : Config) (T : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, z => (numerator c T z + c.a * den c T k (4*z+1)) / R

def ceilDiv (a b : Nat) : Nat := (a+b-1)/b

def up (z : Nat) : Nat → Nat
  | 0 => R
  | k+1 => ceilDiv (up z k * z) R

def val (c : Config) (T : Nat → Nat) (z : Nat) : Nat :=
  up (ceilDiv (c.L * raw c T z) (den c T 20 z)) 16

def row (c : Config) (T : Nat → Nat) (z : Nat) : Bool :=
  (den c T 20 z > 0) &&
    (den c T 20 (z+c.n) > 0) &&
    (den c T 20 (z+2*c.n) > 0) &&
    (val c T z + val c T (z+c.n) + val c T (z+2*c.n) ≤ c.peak)

def atRow (c : Config) (T : Nat → Nat) (z : Nat) : Bool :=
  (z % 3 == 0) || (c.vf ≤ T z && T z ≤ c.vmax && row c T z)

def block (c : Config) (T : Nat → Nat) (i : Nat) : Nat → Bool
  | 0 => true
  | m+1 => block c T i m && atRow c T (i+m)

theorem block_iff (c : Config) (T : Nat → Nat) (i m : Nat) :
    block c T i m = true ↔ ∀ j, i ≤ j → j < i+m → atRow c T j = true := by
  induction m with
  | zero =>
    rw [block]
    exact ⟨fun _ j hj hk => by omega, fun _ => rfl⟩
  | succ m ih =>
    rw [block, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,hm⟩ j hj hk
      by_cases ht : j = i+m
      · exact ht.symm ▸ hm
      · exact h j hj (by omega)
    · intro h
      exact ⟨fun j hj hk => h j hj (by omega), h _ (by omega) (by omega)⟩

theorem join (c : Config) (T : Nat → Nat) (i m n : Nat)
    (left : block c T i m = true)
    (right : block c T (i+m) n = true) : block c T i (m+n) = true := by
  rw [block_iff] at *
  intro j hj hk
  by_cases h : j < i+m
  · exact left j hj h
  · exact right j (by omega) (by omega)

#print axioms block_iff
#print axioms join

end CollatzLocal.Narrow.DensityRoute.Port.Profile
end

