module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1495 : Nat → Nat := table64% "c1495.dat"

theorem checked1495 : tested item1495 1298022631072 := by
  constructor <;> decide +kernel

noncomputable def item1496 : Nat → Nat := table64% "c1496.dat"

theorem checked1496 : tested item1496 1807151605472 := by
  constructor <;> decide +kernel

noncomputable def item1498 : Nat → Nat := table64% "c1498.dat"

theorem checked1498 : tested item1498 4095275270016 := by
  constructor <;> decide +kernel

noncomputable def item1499 : Nat → Nat := table64% "c1499.dat"

theorem checked1499 : tested item1499 1348458227072 := by
  constructor <;> decide +kernel

noncomputable def item1501 : Nat → Nat := table64% "c1501.dat"

theorem checked1501 : tested item1501 1045295221616 := by
  constructor <;> decide +kernel

noncomputable def item1502 : Nat → Nat := table64% "c1502.dat"

theorem checked1502 : tested item1502 2550424268288 := by
  constructor <;> decide +kernel

#print axioms checked1502

end CollatzLocal.Frugal.Gain.Books.Archive
end
