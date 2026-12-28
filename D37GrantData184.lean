module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1657 : Nat → Nat := table64% "c1657.dat"

theorem checked1657 : tested item1657 2003935076608 := by
  constructor <;> decide +kernel

noncomputable def item1658 : Nat → Nat := table64% "c1658.dat"

theorem checked1658 : tested item1658 1308872343488 := by
  constructor <;> decide +kernel

noncomputable def item1660 : Nat → Nat := table64% "c1660.dat"

theorem checked1660 : tested item1660 3135558438016 := by
  constructor <;> decide +kernel

noncomputable def item1661 : Nat → Nat := table64% "c1661.dat"

theorem checked1661 : tested item1661 675765866992 := by
  constructor <;> decide +kernel

noncomputable def item1663 : Nat → Nat := table64% "c1663.dat"

theorem checked1663 : tested item1663 1965295871776 := by
  constructor <;> decide +kernel

noncomputable def item1664 : Nat → Nat := table64% "c1664.dat"

theorem checked1664 : tested item1664 6695735973888 := by
  constructor <;> decide +kernel

#print axioms checked1664

end CollatzLocal.Frugal.Gain.Books.Archive
end
