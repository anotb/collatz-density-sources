module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1306 : Nat → Nat := table64% "c1306.dat"

theorem checked1306 : tested item1306 2862209846720 := by
  constructor <;> decide +kernel

noncomputable def item1307 : Nat → Nat := table64% "c1307.dat"

theorem checked1307 : tested item1307 1431348716160 := by
  constructor <;> decide +kernel

noncomputable def item1309 : Nat → Nat := table64% "c1309.dat"

theorem checked1309 : tested item1309 2085788330304 := by
  constructor <;> decide +kernel

noncomputable def item1310 : Nat → Nat := table64% "c1310.dat"

theorem checked1310 : tested item1310 1521194391488 := by
  constructor <;> decide +kernel

noncomputable def item1312 : Nat → Nat := table64% "c1312.dat"

theorem checked1312 : tested item1312 603313229248 := by
  constructor <;> decide +kernel

noncomputable def item1313 : Nat → Nat := table64% "c1313.dat"

theorem checked1313 : tested item1313 1666690620928 := by
  constructor <;> decide +kernel

#print axioms checked1313

end CollatzLocal.Frugal.Gain.Books.Archive
end
