module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1486 : Nat → Nat := table64% "c1486.dat"

theorem checked1486 : tested item1486 1443011446240 := by
  constructor <;> decide +kernel

noncomputable def item1487 : Nat → Nat := table64% "c1487.dat"

theorem checked1487 : tested item1487 3105058273088 := by
  constructor <;> decide +kernel

noncomputable def item1489 : Nat → Nat := table64% "c1489.dat"

theorem checked1489 : tested item1489 1572311807008 := by
  constructor <;> decide +kernel

noncomputable def item1490 : Nat → Nat := table64% "c1490.dat"

theorem checked1490 : tested item1490 524439641648 := by
  constructor <;> decide +kernel

noncomputable def item1492 : Nat → Nat := table64% "c1492.dat"

theorem checked1492 : tested item1492 1888020947968 := by
  constructor <;> decide +kernel

noncomputable def item1493 : Nat → Nat := table64% "c1493.dat"

theorem checked1493 : tested item1493 773984617680 := by
  constructor <;> decide +kernel

#print axioms checked1493

end CollatzLocal.Frugal.Gain.Books.Archive
end
