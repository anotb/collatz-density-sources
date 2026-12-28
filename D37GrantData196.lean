module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1765 : Nat → Nat := table64% "c1765.dat"

theorem checked1765 : tested item1765 1520198299520 := by
  constructor <;> decide +kernel

noncomputable def item1766 : Nat → Nat := table64% "c1766.dat"

theorem checked1766 : tested item1766 2256577823808 := by
  constructor <;> decide +kernel

noncomputable def item1768 : Nat → Nat := table64% "c1768.dat"

theorem checked1768 : tested item1768 2084521473728 := by
  constructor <;> decide +kernel

noncomputable def item1769 : Nat → Nat := table64% "c1769.dat"

theorem checked1769 : tested item1769 695969366496 := by
  constructor <;> decide +kernel

noncomputable def item1771 : Nat → Nat := table64% "c1771.dat"

theorem checked1771 : tested item1771 1200734403936 := by
  constructor <;> decide +kernel

noncomputable def item1772 : Nat → Nat := table64% "c1772.dat"

theorem checked1772 : tested item1772 4203553529024 := by
  constructor <;> decide +kernel

#print axioms checked1772

end CollatzLocal.Frugal.Gain.Books.Archive
end
