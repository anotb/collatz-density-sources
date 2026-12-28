module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1720 : Nat → Nat := table64% "c1720.dat"

theorem checked1720 : tested item1720 1490848370752 := by
  constructor <;> decide +kernel

noncomputable def item1721 : Nat → Nat := table64% "c1721.dat"

theorem checked1721 : tested item1721 5612384383360 := by
  constructor <;> decide +kernel

noncomputable def item1723 : Nat → Nat := table64% "c1723.dat"

theorem checked1723 : tested item1723 1489222870208 := by
  constructor <;> decide +kernel

noncomputable def item1724 : Nat → Nat := table64% "c1724.dat"

theorem checked1724 : tested item1724 417627295640 := by
  constructor <;> decide +kernel

noncomputable def item1726 : Nat → Nat := table64% "c1726.dat"

theorem checked1726 : tested item1726 1179223472352 := by
  constructor <;> decide +kernel

noncomputable def item1727 : Nat → Nat := table64% "c1727.dat"

theorem checked1727 : tested item1727 5917091854592 := by
  constructor <;> decide +kernel

#print axioms checked1727

end CollatzLocal.Frugal.Gain.Books.Archive
end
