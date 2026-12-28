module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1837 : Nat → Nat := table64% "c1837.dat"

theorem checked1837 : tested item1837 1842861749984 := by
  constructor <;> decide +kernel

noncomputable def item1838 : Nat → Nat := table64% "c1838.dat"

theorem checked1838 : tested item1838 6170476813440 := by
  constructor <;> decide +kernel

noncomputable def item1840 : Nat → Nat := table64% "c1840.dat"

theorem checked1840 : tested item1840 1618119528896 := by
  constructor <;> decide +kernel

noncomputable def item1841 : Nat → Nat := table64% "c1841.dat"

theorem checked1841 : tested item1841 680137169856 := by
  constructor <;> decide +kernel

noncomputable def item1843 : Nat → Nat := table64% "c1843.dat"

theorem checked1843 : tested item1843 802518855200 := by
  constructor <;> decide +kernel

noncomputable def item1844 : Nat → Nat := table64% "c1844.dat"

theorem checked1844 : tested item1844 2058578315296 := by
  constructor <;> decide +kernel

#print axioms checked1844

end CollatzLocal.Frugal.Gain.Books.Archive
end
