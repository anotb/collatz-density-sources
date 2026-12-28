module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1540 : Nat → Nat := table64% "c1540.dat"

theorem checked1540 : tested item1540 1260159005536 := by
  constructor <;> decide +kernel

noncomputable def item1541 : Nat → Nat := table64% "c1541.dat"

theorem checked1541 : tested item1541 1785564076096 := by
  constructor <;> decide +kernel

noncomputable def item1543 : Nat → Nat := table64% "c1543.dat"

theorem checked1543 : tested item1543 1193545724320 := by
  constructor <;> decide +kernel

noncomputable def item1544 : Nat → Nat := table64% "c1544.dat"

theorem checked1544 : tested item1544 1015859426976 := by
  constructor <;> decide +kernel

noncomputable def item1546 : Nat → Nat := table64% "c1546.dat"

theorem checked1546 : tested item1546 819176061024 := by
  constructor <;> decide +kernel

noncomputable def item1547 : Nat → Nat := table64% "c1547.dat"

theorem checked1547 : tested item1547 3080514006400 := by
  constructor <;> decide +kernel

#print axioms checked1547

end CollatzLocal.Frugal.Gain.Books.Archive
end
