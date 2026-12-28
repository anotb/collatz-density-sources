module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1513 : Nat → Nat := table64% "c1513.dat"

theorem checked1513 : tested item1513 1051790773568 := by
  constructor <;> decide +kernel

noncomputable def item1514 : Nat → Nat := table64% "c1514.dat"

theorem checked1514 : tested item1514 2003478144128 := by
  constructor <;> decide +kernel

noncomputable def item1516 : Nat → Nat := table64% "c1516.dat"

theorem checked1516 : tested item1516 1377987211008 := by
  constructor <;> decide +kernel

noncomputable def item1517 : Nat → Nat := table64% "c1517.dat"

theorem checked1517 : tested item1517 1193706763904 := by
  constructor <;> decide +kernel

noncomputable def item1519 : Nat → Nat := table64% "c1519.dat"

theorem checked1519 : tested item1519 863758124176 := by
  constructor <;> decide +kernel

noncomputable def item1520 : Nat → Nat := table64% "c1520.dat"

theorem checked1520 : tested item1520 1617370787424 := by
  constructor <;> decide +kernel

#print axioms checked1520

end CollatzLocal.Frugal.Gain.Books.Archive
end
