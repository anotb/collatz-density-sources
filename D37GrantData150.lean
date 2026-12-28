module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1351 : Nat → Nat := table64% "c1351.dat"

theorem checked1351 : tested item1351 1158695075264 := by
  constructor <;> decide +kernel

noncomputable def item1352 : Nat → Nat := table64% "c1352.dat"

theorem checked1352 : tested item1352 3378869664960 := by
  constructor <;> decide +kernel

noncomputable def item1354 : Nat → Nat := table64% "c1354.dat"

theorem checked1354 : tested item1354 2159963190816 := by
  constructor <;> decide +kernel

noncomputable def item1355 : Nat → Nat := table64% "c1355.dat"

theorem checked1355 : tested item1355 658842743040 := by
  constructor <;> decide +kernel

noncomputable def item1357 : Nat → Nat := table64% "c1357.dat"

theorem checked1357 : tested item1357 819345958768 := by
  constructor <;> decide +kernel

noncomputable def item1358 : Nat → Nat := table64% "c1358.dat"

theorem checked1358 : tested item1358 1696316891680 := by
  constructor <;> decide +kernel

#print axioms checked1358

end CollatzLocal.Frugal.Gain.Books.Archive
end
