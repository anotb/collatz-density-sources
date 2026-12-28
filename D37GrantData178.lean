module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1603 : Nat → Nat := table64% "c1603.dat"

theorem checked1603 : tested item1603 1457226440896 := by
  constructor <;> decide +kernel

noncomputable def item1604 : Nat → Nat := table64% "c1604.dat"

theorem checked1604 : tested item1604 1214455685504 := by
  constructor <;> decide +kernel

noncomputable def item1606 : Nat → Nat := table64% "c1606.dat"

theorem checked1606 : tested item1606 5697670523264 := by
  constructor <;> decide +kernel

noncomputable def item1607 : Nat → Nat := table64% "c1607.dat"

theorem checked1607 : tested item1607 633527603296 := by
  constructor <;> decide +kernel

noncomputable def item1609 : Nat → Nat := table64% "c1609.dat"

theorem checked1609 : tested item1609 1287356303136 := by
  constructor <;> decide +kernel

noncomputable def item1610 : Nat → Nat := table64% "c1610.dat"

theorem checked1610 : tested item1610 5663965811328 := by
  constructor <;> decide +kernel

#print axioms checked1610

end CollatzLocal.Frugal.Gain.Books.Archive
end
