module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1846 : Nat → Nat := table64% "c1846.dat"

theorem checked1846 : tested item1846 1478328150400 := by
  constructor <;> decide +kernel

noncomputable def item1847 : Nat → Nat := table64% "c1847.dat"

theorem checked1847 : tested item1847 1295848032704 := by
  constructor <;> decide +kernel

noncomputable def item1849 : Nat → Nat := table64% "c1849.dat"

theorem checked1849 : tested item1849 1975125355424 := by
  constructor <;> decide +kernel

noncomputable def item1850 : Nat → Nat := table64% "c1850.dat"

theorem checked1850 : tested item1850 712484970656 := by
  constructor <;> decide +kernel

noncomputable def item1852 : Nat → Nat := table64% "c1852.dat"

theorem checked1852 : tested item1852 834755258928 := by
  constructor <;> decide +kernel

noncomputable def item1853 : Nat → Nat := table64% "c1853.dat"

theorem checked1853 : tested item1853 7588134605312 := by
  constructor <;> decide +kernel

#print axioms checked1853

end CollatzLocal.Frugal.Gain.Books.Archive
end
