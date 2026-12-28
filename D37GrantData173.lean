module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1558 : Nat → Nat := table64% "c1558.dat"

theorem checked1558 : tested item1558 726931900448 := by
  constructor <;> decide +kernel

noncomputable def item1559 : Nat → Nat := table64% "c1559.dat"

theorem checked1559 : tested item1559 2830024286912 := by
  constructor <;> decide +kernel

noncomputable def item1561 : Nat → Nat := table64% "c1561.dat"

theorem checked1561 : tested item1561 2943380829184 := by
  constructor <;> decide +kernel

noncomputable def item1562 : Nat → Nat := table64% "c1562.dat"

theorem checked1562 : tested item1562 665408401280 := by
  constructor <;> decide +kernel

noncomputable def item1564 : Nat → Nat := table64% "c1564.dat"

theorem checked1564 : tested item1564 1683176567040 := by
  constructor <;> decide +kernel

noncomputable def item1565 : Nat → Nat := table64% "c1565.dat"

theorem checked1565 : tested item1565 6913248255232 := by
  constructor <;> decide +kernel

#print axioms checked1565

end CollatzLocal.Frugal.Gain.Books.Archive
end
