module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1288 : Nat → Nat := table64% "c1288.dat"

theorem checked1288 : tested item1288 899029376640 := by
  constructor <;> decide +kernel

noncomputable def item1289 : Nat → Nat := table64% "c1289.dat"

theorem checked1289 : tested item1289 2350479551968 := by
  constructor <;> decide +kernel

noncomputable def item1291 : Nat → Nat := table64% "c1291.dat"

theorem checked1291 : tested item1291 6115022265344 := by
  constructor <;> decide +kernel

noncomputable def item1292 : Nat → Nat := table64% "c1292.dat"

theorem checked1292 : tested item1292 537295287488 := by
  constructor <;> decide +kernel

noncomputable def item1294 : Nat → Nat := table64% "c1294.dat"

theorem checked1294 : tested item1294 760456381232 := by
  constructor <;> decide +kernel

noncomputable def item1295 : Nat → Nat := table64% "c1295.dat"

theorem checked1295 : tested item1295 3746137730304 := by
  constructor <;> decide +kernel

#print axioms checked1295

end CollatzLocal.Frugal.Gain.Books.Archive
end
