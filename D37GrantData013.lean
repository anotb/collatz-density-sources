module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item118 : Nat → Nat := table64% "c0118.dat"

theorem checked118 : tested item118 2281859124864 := by
  constructor <;> decide +kernel

noncomputable def item119 : Nat → Nat := table64% "c0119.dat"

theorem checked119 : tested item119 1346363425952 := by
  constructor <;> decide +kernel

noncomputable def item121 : Nat → Nat := table64% "c0121.dat"

theorem checked121 : tested item121 10666850242944 := by
  constructor <;> decide +kernel

noncomputable def item122 : Nat → Nat := table64% "c0122.dat"

theorem checked122 : tested item122 1146038543760 := by
  constructor <;> decide +kernel

noncomputable def item124 : Nat → Nat := table64% "c0124.dat"

theorem checked124 : tested item124 1758775169120 := by
  constructor <;> decide +kernel

noncomputable def item125 : Nat → Nat := table64% "c0125.dat"

theorem checked125 : tested item125 2645736129984 := by
  constructor <;> decide +kernel

#print axioms checked125

end CollatzLocal.Frugal.Gain.Books.Archive
end
