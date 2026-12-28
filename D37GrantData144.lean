module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1297 : Nat → Nat := table64% "c1297.dat"

theorem checked1297 : tested item1297 2214607296864 := by
  constructor <;> decide +kernel

noncomputable def item1298 : Nat → Nat := table64% "c1298.dat"

theorem checked1298 : tested item1298 1987527270816 := by
  constructor <;> decide +kernel

noncomputable def item1300 : Nat → Nat := table64% "c1300.dat"

theorem checked1300 : tested item1300 1326507603648 := by
  constructor <;> decide +kernel

noncomputable def item1301 : Nat → Nat := table64% "c1301.dat"

theorem checked1301 : tested item1301 1206180750720 := by
  constructor <;> decide +kernel

noncomputable def item1303 : Nat → Nat := table64% "c1303.dat"

theorem checked1303 : tested item1303 670014961408 := by
  constructor <;> decide +kernel

noncomputable def item1304 : Nat → Nat := table64% "c1304.dat"

theorem checked1304 : tested item1304 1045923454880 := by
  constructor <;> decide +kernel

#print axioms checked1304

end CollatzLocal.Frugal.Gain.Books.Archive
end
