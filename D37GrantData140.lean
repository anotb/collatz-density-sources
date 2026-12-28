module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1261 : Nat → Nat := table64% "c1261.dat"

theorem checked1261 : tested item1261 717730393184 := by
  constructor <;> decide +kernel

noncomputable def item1262 : Nat → Nat := table64% "c1262.dat"

theorem checked1262 : tested item1262 2802481184384 := by
  constructor <;> decide +kernel

noncomputable def item1264 : Nat → Nat := table64% "c1264.dat"

theorem checked1264 : tested item1264 1750682791904 := by
  constructor <;> decide +kernel

noncomputable def item1265 : Nat → Nat := table64% "c1265.dat"

theorem checked1265 : tested item1265 605966959392 := by
  constructor <;> decide +kernel

noncomputable def item1267 : Nat → Nat := table64% "c1267.dat"

theorem checked1267 : tested item1267 1297803981472 := by
  constructor <;> decide +kernel

noncomputable def item1268 : Nat → Nat := table64% "c1268.dat"

theorem checked1268 : tested item1268 1535855187776 := by
  constructor <;> decide +kernel

#print axioms checked1268

end CollatzLocal.Frugal.Gain.Books.Archive
end
