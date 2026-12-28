module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1828 : Nat → Nat := table64% "c1828.dat"

theorem checked1828 : tested item1828 907266074032 := by
  constructor <;> decide +kernel

noncomputable def item1829 : Nat → Nat := table64% "c1829.dat"

theorem checked1829 : tested item1829 3666826618176 := by
  constructor <;> decide +kernel

noncomputable def item1831 : Nat → Nat := table64% "c1831.dat"

theorem checked1831 : tested item1831 1386236958080 := by
  constructor <;> decide +kernel

noncomputable def item1832 : Nat → Nat := table64% "c1832.dat"

theorem checked1832 : tested item1832 766622363440 := by
  constructor <;> decide +kernel

noncomputable def item1834 : Nat → Nat := table64% "c1834.dat"

theorem checked1834 : tested item1834 909185470160 := by
  constructor <;> decide +kernel

noncomputable def item1835 : Nat → Nat := table64% "c1835.dat"

theorem checked1835 : tested item1835 2645203666304 := by
  constructor <;> decide +kernel

#print axioms checked1835

end CollatzLocal.Frugal.Gain.Books.Archive
end
