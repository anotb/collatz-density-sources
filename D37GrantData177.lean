module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1594 : Nat → Nat := table64% "c1594.dat"

theorem checked1594 : tested item1594 1138239640288 := by
  constructor <;> decide +kernel

noncomputable def item1595 : Nat → Nat := table64% "c1595.dat"

theorem checked1595 : tested item1595 6178720231616 := by
  constructor <;> decide +kernel

noncomputable def item1597 : Nat → Nat := table64% "c1597.dat"

theorem checked1597 : tested item1597 1304504150464 := by
  constructor <;> decide +kernel

noncomputable def item1598 : Nat → Nat := table64% "c1598.dat"

theorem checked1598 : tested item1598 627677117344 := by
  constructor <;> decide +kernel

noncomputable def item1600 : Nat → Nat := table64% "c1600.dat"

theorem checked1600 : tested item1600 873128293168 := by
  constructor <;> decide +kernel

noncomputable def item1601 : Nat → Nat := table64% "c1601.dat"

theorem checked1601 : tested item1601 1568402456096 := by
  constructor <;> decide +kernel

#print axioms checked1601

end CollatzLocal.Frugal.Gain.Books.Archive
end
