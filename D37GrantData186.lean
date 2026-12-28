module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1675 : Nat → Nat := table64% "c1675.dat"

theorem checked1675 : tested item1675 848992910864 := by
  constructor <;> decide +kernel

noncomputable def item1676 : Nat → Nat := table64% "c1676.dat"

theorem checked1676 : tested item1676 2587604046976 := by
  constructor <;> decide +kernel

noncomputable def item1678 : Nat → Nat := table64% "c1678.dat"

theorem checked1678 : tested item1678 1855565448960 := by
  constructor <;> decide +kernel

noncomputable def item1679 : Nat → Nat := table64% "c1679.dat"

theorem checked1679 : tested item1679 1679210630592 := by
  constructor <;> decide +kernel

noncomputable def item1681 : Nat → Nat := table64% "c1681.dat"

theorem checked1681 : tested item1681 788041380864 := by
  constructor <;> decide +kernel

noncomputable def item1682 : Nat → Nat := table64% "c1682.dat"

theorem checked1682 : tested item1682 1390648844608 := by
  constructor <;> decide +kernel

#print axioms checked1682

end CollatzLocal.Frugal.Gain.Books.Archive
end
