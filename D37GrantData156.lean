module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1405 : Nat → Nat := table64% "c1405.dat"

theorem checked1405 : tested item1405 1732634793024 := by
  constructor <;> decide +kernel

noncomputable def item1406 : Nat → Nat := table64% "c1406.dat"

theorem checked1406 : tested item1406 2144890104864 := by
  constructor <;> decide +kernel

noncomputable def item1408 : Nat → Nat := table64% "c1408.dat"

theorem checked1408 : tested item1408 1257282686624 := by
  constructor <;> decide +kernel

noncomputable def item1409 : Nat → Nat := table64% "c1409.dat"

theorem checked1409 : tested item1409 815560505232 := by
  constructor <;> decide +kernel

noncomputable def item1411 : Nat → Nat := table64% "c1411.dat"

theorem checked1411 : tested item1411 1076368783904 := by
  constructor <;> decide +kernel

noncomputable def item1412 : Nat → Nat := table64% "c1412.dat"

theorem checked1412 : tested item1412 878153005120 := by
  constructor <;> decide +kernel

#print axioms checked1412

end CollatzLocal.Frugal.Gain.Books.Archive
end
