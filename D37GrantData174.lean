module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1567 : Nat → Nat := table64% "c1567.dat"

theorem checked1567 : tested item1567 1534159866304 := by
  constructor <;> decide +kernel

noncomputable def item1568 : Nat → Nat := table64% "c1568.dat"

theorem checked1568 : tested item1568 1308658431200 := by
  constructor <;> decide +kernel

noncomputable def item1570 : Nat → Nat := table64% "c1570.dat"

theorem checked1570 : tested item1570 2230464700192 := by
  constructor <;> decide +kernel

noncomputable def item1571 : Nat → Nat := table64% "c1571.dat"

theorem checked1571 : tested item1571 1081276661024 := by
  constructor <;> decide +kernel

noncomputable def item1573 : Nat → Nat := table64% "c1573.dat"

theorem checked1573 : tested item1573 928290522992 := by
  constructor <;> decide +kernel

noncomputable def item1574 : Nat → Nat := table64% "c1574.dat"

theorem checked1574 : tested item1574 994509092768 := by
  constructor <;> decide +kernel

#print axioms checked1574

end CollatzLocal.Frugal.Gain.Books.Archive
end
