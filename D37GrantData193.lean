module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1738 : Nat → Nat := table64% "c1738.dat"

theorem checked1738 : tested item1738 1408728314624 := by
  constructor <;> decide +kernel

noncomputable def item1739 : Nat → Nat := table64% "c1739.dat"

theorem checked1739 : tested item1739 3753017107584 := by
  constructor <;> decide +kernel

noncomputable def item1741 : Nat → Nat := table64% "c1741.dat"

theorem checked1741 : tested item1741 3608754866944 := by
  constructor <;> decide +kernel

noncomputable def item1742 : Nat → Nat := table64% "c1742.dat"

theorem checked1742 : tested item1742 1400871743328 := by
  constructor <;> decide +kernel

noncomputable def item1744 : Nat → Nat := table64% "c1744.dat"

theorem checked1744 : tested item1744 1210337885824 := by
  constructor <;> decide +kernel

noncomputable def item1745 : Nat → Nat := table64% "c1745.dat"

theorem checked1745 : tested item1745 2026907664896 := by
  constructor <;> decide +kernel

#print axioms checked1745

end CollatzLocal.Frugal.Gain.Books.Archive
end
