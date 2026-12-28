module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1279 : Nat → Nat := table64% "c1279.dat"

theorem checked1279 : tested item1279 1414776963712 := by
  constructor <;> decide +kernel

noncomputable def item1280 : Nat → Nat := table64% "c1280.dat"

theorem checked1280 : tested item1280 2010097981600 := by
  constructor <;> decide +kernel

noncomputable def item1282 : Nat → Nat := table64% "c1282.dat"

theorem checked1282 : tested item1282 3619684257024 := by
  constructor <;> decide +kernel

noncomputable def item1283 : Nat → Nat := table64% "c1283.dat"

theorem checked1283 : tested item1283 964239717824 := by
  constructor <;> decide +kernel

noncomputable def item1285 : Nat → Nat := table64% "c1285.dat"

theorem checked1285 : tested item1285 848233985840 := by
  constructor <;> decide +kernel

noncomputable def item1286 : Nat → Nat := table64% "c1286.dat"

theorem checked1286 : tested item1286 2850842065408 := by
  constructor <;> decide +kernel

#print axioms checked1286

end CollatzLocal.Frugal.Gain.Books.Archive
end
