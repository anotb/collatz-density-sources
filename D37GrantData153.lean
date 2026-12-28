module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1378 : Nat → Nat := table64% "c1378.dat"

theorem checked1378 : tested item1378 1987366058304 := by
  constructor <;> decide +kernel

noncomputable def item1379 : Nat → Nat := table64% "c1379.dat"

theorem checked1379 : tested item1379 3643564989888 := by
  constructor <;> decide +kernel

noncomputable def item1381 : Nat → Nat := table64% "c1381.dat"

theorem checked1381 : tested item1381 1275152561024 := by
  constructor <;> decide +kernel

noncomputable def item1382 : Nat → Nat := table64% "c1382.dat"

theorem checked1382 : tested item1382 1886726585696 := by
  constructor <;> decide +kernel

noncomputable def item1384 : Nat → Nat := table64% "c1384.dat"

theorem checked1384 : tested item1384 1714565415424 := by
  constructor <;> decide +kernel

noncomputable def item1385 : Nat → Nat := table64% "c1385.dat"

theorem checked1385 : tested item1385 1149356058880 := by
  constructor <;> decide +kernel

#print axioms checked1385

end CollatzLocal.Frugal.Gain.Books.Archive
end
