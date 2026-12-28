module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1216 : Nat → Nat := table64% "c1216.dat"

theorem checked1216 : tested item1216 1133106254304 := by
  constructor <;> decide +kernel

noncomputable def item1217 : Nat → Nat := table64% "c1217.dat"

theorem checked1217 : tested item1217 2213591184320 := by
  constructor <;> decide +kernel

noncomputable def item1219 : Nat → Nat := table64% "c1219.dat"

theorem checked1219 : tested item1219 2369268741536 := by
  constructor <;> decide +kernel

noncomputable def item1220 : Nat → Nat := table64% "c1220.dat"

theorem checked1220 : tested item1220 1856513229568 := by
  constructor <;> decide +kernel

noncomputable def item1222 : Nat → Nat := table64% "c1222.dat"

theorem checked1222 : tested item1222 795008892960 := by
  constructor <;> decide +kernel

noncomputable def item1223 : Nat → Nat := table64% "c1223.dat"

theorem checked1223 : tested item1223 1711183778624 := by
  constructor <;> decide +kernel

#print axioms checked1223

end CollatzLocal.Frugal.Gain.Books.Archive
end
