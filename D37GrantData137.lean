module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1234 : Nat → Nat := table64% "c1234.dat"

theorem checked1234 : tested item1234 1043238133600 := by
  constructor <;> decide +kernel

noncomputable def item1235 : Nat → Nat := table64% "c1235.dat"

theorem checked1235 : tested item1235 5460197591424 := by
  constructor <;> decide +kernel

noncomputable def item1237 : Nat → Nat := table64% "c1237.dat"

theorem checked1237 : tested item1237 1275494291296 := by
  constructor <;> decide +kernel

noncomputable def item1238 : Nat → Nat := table64% "c1238.dat"

theorem checked1238 : tested item1238 398775116648 := by
  constructor <;> decide +kernel

noncomputable def item1240 : Nat → Nat := table64% "c1240.dat"

theorem checked1240 : tested item1240 1107885037024 := by
  constructor <;> decide +kernel

noncomputable def item1241 : Nat → Nat := table64% "c1241.dat"

theorem checked1241 : tested item1241 4041060913920 := by
  constructor <;> decide +kernel

#print axioms checked1241

end CollatzLocal.Frugal.Gain.Books.Archive
end
