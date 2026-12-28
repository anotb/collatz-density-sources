module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1423 : Nat → Nat := table64% "c1423.dat"

theorem checked1423 : tested item1423 955588162688 := by
  constructor <;> decide +kernel

noncomputable def item1424 : Nat → Nat := table64% "c1424.dat"

theorem checked1424 : tested item1424 3326983572352 := by
  constructor <;> decide +kernel

noncomputable def item1426 : Nat → Nat := table64% "c1426.dat"

theorem checked1426 : tested item1426 1487999779456 := by
  constructor <;> decide +kernel

noncomputable def item1427 : Nat → Nat := table64% "c1427.dat"

theorem checked1427 : tested item1427 620166632112 := by
  constructor <;> decide +kernel

noncomputable def item1429 : Nat → Nat := table64% "c1429.dat"

theorem checked1429 : tested item1429 729339691760 := by
  constructor <;> decide +kernel

noncomputable def item1430 : Nat → Nat := table64% "c1430.dat"

theorem checked1430 : tested item1430 1878807580864 := by
  constructor <;> decide +kernel

#print axioms checked1430

end CollatzLocal.Frugal.Gain.Books.Archive
end
