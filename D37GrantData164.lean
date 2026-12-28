module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1477 : Nat → Nat := table64% "c1477.dat"

theorem checked1477 : tested item1477 1301963232224 := by
  constructor <;> decide +kernel

noncomputable def item1478 : Nat → Nat := table64% "c1478.dat"

theorem checked1478 : tested item1478 3417677133056 := by
  constructor <;> decide +kernel

noncomputable def item1480 : Nat → Nat := table64% "c1480.dat"

theorem checked1480 : tested item1480 1872401184544 := by
  constructor <;> decide +kernel

noncomputable def item1481 : Nat → Nat := table64% "c1481.dat"

theorem checked1481 : tested item1481 507215185880 := by
  constructor <;> decide +kernel

noncomputable def item1483 : Nat → Nat := table64% "c1483.dat"

theorem checked1483 : tested item1483 929679122464 := by
  constructor <;> decide +kernel

noncomputable def item1484 : Nat → Nat := table64% "c1484.dat"

theorem checked1484 : tested item1484 3899293643264 := by
  constructor <;> decide +kernel

#print axioms checked1484

end CollatzLocal.Frugal.Gain.Books.Archive
end
