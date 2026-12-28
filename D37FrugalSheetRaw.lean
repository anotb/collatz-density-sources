module
public import D37FrugalOrbitRaw
@[expose] public section
namespace CollatzLocal.Frugal
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (Config)

def credit (W : Nat → Nat) (i : Nat) := if i%3=0 then 0 else W i % (base-1)

def cash (W : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => cash W a t + credit W (a+t)

def compare (s u w : Nat) (W V : Nat → Nat) (i : Nat) :=
  i%3 == 0 || leAll N (w*W i) (u*get s V i 3)

def sheet (s u w : Nat) (W V : Nat → Nat) (a : Nat) : Nat → Bool
  | 0 => true
  | t+1 => sheet s u w W V a t && compare s u w W V (a+t)

theorem skip0 (s u w : Nat) (W V : Nat → Nat) :
    sheet s u w W V 0 1 = true := by rfl
#print axioms skip0
end CollatzLocal.Frugal
end
