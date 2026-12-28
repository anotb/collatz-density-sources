module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2089 : Nat → Nat := table64% "c2089.dat"

theorem checked2089 : tested item2089 2330516682944 := by
  constructor <;> decide +kernel

noncomputable def item2090 : Nat → Nat := table64% "c2090.dat"

theorem checked2090 : tested item2090 1165285124832 := by
  constructor <;> decide +kernel

noncomputable def item2092 : Nat → Nat := table64% "c2092.dat"

theorem checked2092 : tested item2092 1998262699328 := by
  constructor <;> decide +kernel

noncomputable def item2093 : Nat → Nat := table64% "c2093.dat"

theorem checked2093 : tested item2093 846398527728 := by
  constructor <;> decide +kernel

noncomputable def item2095 : Nat → Nat := table64% "c2095.dat"

theorem checked2095 : tested item2095 1278759215200 := by
  constructor <;> decide +kernel

noncomputable def item2096 : Nat → Nat := table64% "c2096.dat"

theorem checked2096 : tested item2096 11215528867840 := by
  constructor <;> decide +kernel

#print axioms checked2096

end CollatzLocal.Frugal.Gain.Books.Archive
end
