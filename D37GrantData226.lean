module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2035 : Nat → Nat := table64% "c2035.dat"

theorem checked2035 : tested item2035 3107614431744 := by
  constructor <;> decide +kernel

noncomputable def item2036 : Nat → Nat := table64% "c2036.dat"

theorem checked2036 : tested item2036 1496802120480 := by
  constructor <;> decide +kernel

noncomputable def item2038 : Nat → Nat := table64% "c2038.dat"

theorem checked2038 : tested item2038 2364177507008 := by
  constructor <;> decide +kernel

noncomputable def item2039 : Nat → Nat := table64% "c2039.dat"

theorem checked2039 : tested item2039 1796026525920 := by
  constructor <;> decide +kernel

noncomputable def item2041 : Nat → Nat := table64% "c2041.dat"

theorem checked2041 : tested item2041 590355015712 := by
  constructor <;> decide +kernel

noncomputable def item2042 : Nat → Nat := table64% "c2042.dat"

theorem checked2042 : tested item2042 1971399482208 := by
  constructor <;> decide +kernel

#print axioms checked2042

end CollatzLocal.Frugal.Gain.Books.Archive
end
