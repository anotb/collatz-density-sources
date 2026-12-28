module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1270 : Nat → Nat := table64% "c1270.dat"

theorem checked1270 : tested item1270 985947265456 := by
  constructor <;> decide +kernel

noncomputable def item1271 : Nat → Nat := table64% "c1271.dat"

theorem checked1271 : tested item1271 3264360942784 := by
  constructor <;> decide +kernel

noncomputable def item1273 : Nat → Nat := table64% "c1273.dat"

theorem checked1273 : tested item1273 3257987230272 := by
  constructor <;> decide +kernel

noncomputable def item1274 : Nat → Nat := table64% "c1274.dat"

theorem checked1274 : tested item1274 1411925990464 := by
  constructor <;> decide +kernel

noncomputable def item1276 : Nat → Nat := table64% "c1276.dat"

theorem checked1276 : tested item1276 1006439311200 := by
  constructor <;> decide +kernel

noncomputable def item1277 : Nat → Nat := table64% "c1277.dat"

theorem checked1277 : tested item1277 1393543741120 := by
  constructor <;> decide +kernel

#print axioms checked1277

end CollatzLocal.Frugal.Gain.Books.Archive
end
