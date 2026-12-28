module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1243 : Nat → Nat := table64% "c1243.dat"

theorem checked1243 : tested item1243 1380832683456 := by
  constructor <;> decide +kernel

noncomputable def item1244 : Nat → Nat := table64% "c1244.dat"

theorem checked1244 : tested item1244 1269289094784 := by
  constructor <;> decide +kernel

noncomputable def item1246 : Nat → Nat := table64% "c1246.dat"

theorem checked1246 : tested item1246 1667332414112 := by
  constructor <;> decide +kernel

noncomputable def item1247 : Nat → Nat := table64% "c1247.dat"

theorem checked1247 : tested item1247 866641168448 := by
  constructor <;> decide +kernel

noncomputable def item1249 : Nat → Nat := table64% "c1249.dat"

theorem checked1249 : tested item1249 1017347753088 := by
  constructor <;> decide +kernel

noncomputable def item1250 : Nat → Nat := table64% "c1250.dat"

theorem checked1250 : tested item1250 1202824005552 := by
  constructor <;> decide +kernel

#print axioms checked1250

end CollatzLocal.Frugal.Gain.Books.Archive
end
