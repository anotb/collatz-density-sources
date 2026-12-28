module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1900 : Nat → Nat := table64% "c1900.dat"

theorem checked1900 : tested item1900 2013068644352 := by
  constructor <;> decide +kernel

noncomputable def item1901 : Nat → Nat := table64% "c1901.dat"

theorem checked1901 : tested item1901 2101276597568 := by
  constructor <;> decide +kernel

noncomputable def item1903 : Nat → Nat := table64% "c1903.dat"

theorem checked1903 : tested item1903 6586944614400 := by
  constructor <;> decide +kernel

noncomputable def item1904 : Nat → Nat := table64% "c1904.dat"

theorem checked1904 : tested item1904 575392366112 := by
  constructor <;> decide +kernel

noncomputable def item1906 : Nat → Nat := table64% "c1906.dat"

theorem checked1906 : tested item1906 1601125795488 := by
  constructor <;> decide +kernel

noncomputable def item1907 : Nat → Nat := table64% "c1907.dat"

theorem checked1907 : tested item1907 6115175334272 := by
  constructor <;> decide +kernel

#print axioms checked1907

end CollatzLocal.Frugal.Gain.Books.Archive
end
