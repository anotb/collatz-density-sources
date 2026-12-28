module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1198 : Nat → Nat := table64% "c1198.dat"

theorem checked1198 : tested item1198 1247106793824 := by
  constructor <;> decide +kernel

noncomputable def item1199 : Nat → Nat := table64% "c1199.dat"

theorem checked1199 : tested item1199 1549132212512 := by
  constructor <;> decide +kernel

noncomputable def item1201 : Nat → Nat := table64% "c1201.dat"

theorem checked1201 : tested item1201 2524566315520 := by
  constructor <;> decide +kernel

noncomputable def item1202 : Nat → Nat := table64% "c1202.dat"

theorem checked1202 : tested item1202 577371308272 := by
  constructor <;> decide +kernel

noncomputable def item1204 : Nat → Nat := table64% "c1204.dat"

theorem checked1204 : tested item1204 964667417168 := by
  constructor <;> decide +kernel

noncomputable def item1205 : Nat → Nat := table64% "c1205.dat"

theorem checked1205 : tested item1205 3302509348928 := by
  constructor <;> decide +kernel

#print axioms checked1205

end CollatzLocal.Frugal.Gain.Books.Archive
end
