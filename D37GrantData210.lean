module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1891 : Nat → Nat := table64% "c1891.dat"

theorem checked1891 : tested item1891 3416435201088 := by
  constructor <;> decide +kernel

noncomputable def item1892 : Nat → Nat := table64% "c1892.dat"

theorem checked1892 : tested item1892 1392371508224 := by
  constructor <;> decide +kernel

noncomputable def item1894 : Nat → Nat := table64% "c1894.dat"

theorem checked1894 : tested item1894 1419727161056 := by
  constructor <;> decide +kernel

noncomputable def item1895 : Nat → Nat := table64% "c1895.dat"

theorem checked1895 : tested item1895 606885434192 := by
  constructor <;> decide +kernel

noncomputable def item1897 : Nat → Nat := table64% "c1897.dat"

theorem checked1897 : tested item1897 1110774596480 := by
  constructor <;> decide +kernel

noncomputable def item1898 : Nat → Nat := table64% "c1898.dat"

theorem checked1898 : tested item1898 1077043972704 := by
  constructor <;> decide +kernel

#print axioms checked1898

end CollatzLocal.Frugal.Gain.Books.Archive
end
