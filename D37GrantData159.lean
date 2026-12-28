module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1432 : Nat → Nat := table64% "c1432.dat"

theorem checked1432 : tested item1432 814499419936 := by
  constructor <;> decide +kernel

noncomputable def item1433 : Nat → Nat := table64% "c1433.dat"

theorem checked1433 : tested item1433 2697665058112 := by
  constructor <;> decide +kernel

noncomputable def item1435 : Nat → Nat := table64% "c1435.dat"

theorem checked1435 : tested item1435 5536102762944 := by
  constructor <;> decide +kernel

noncomputable def item1436 : Nat → Nat := table64% "c1436.dat"

theorem checked1436 : tested item1436 1063962020176 := by
  constructor <;> decide +kernel

noncomputable def item1438 : Nat → Nat := table64% "c1438.dat"

theorem checked1438 : tested item1438 1292318622656 := by
  constructor <;> decide +kernel

noncomputable def item1439 : Nat → Nat := table64% "c1439.dat"

theorem checked1439 : tested item1439 1111717102048 := by
  constructor <;> decide +kernel

#print axioms checked1439

end CollatzLocal.Frugal.Gain.Books.Archive
end
