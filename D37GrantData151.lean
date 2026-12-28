module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1360 : Nat → Nat := table64% "c1360.dat"

theorem checked1360 : tested item1360 1495036047872 := by
  constructor <;> decide +kernel

noncomputable def item1361 : Nat → Nat := table64% "c1361.dat"

theorem checked1361 : tested item1361 1475960056384 := by
  constructor <;> decide +kernel

noncomputable def item1363 : Nat → Nat := table64% "c1363.dat"

theorem checked1363 : tested item1363 3605347915456 := by
  constructor <;> decide +kernel

noncomputable def item1364 : Nat → Nat := table64% "c1364.dat"

theorem checked1364 : tested item1364 802742891264 := by
  constructor <;> decide +kernel

noncomputable def item1366 : Nat → Nat := table64% "c1366.dat"

theorem checked1366 : tested item1366 1414563857408 := by
  constructor <;> decide +kernel

noncomputable def item1367 : Nat → Nat := table64% "c1367.dat"

theorem checked1367 : tested item1367 17885250629632 := by
  constructor <;> decide +kernel

#print axioms checked1367

end CollatzLocal.Frugal.Gain.Books.Archive
end
