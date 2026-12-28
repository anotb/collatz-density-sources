module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1531 : Nat → Nat := table64% "c1531.dat"

theorem checked1531 : tested item1531 745660889824 := by
  constructor <;> decide +kernel

noncomputable def item1532 : Nat → Nat := table64% "c1532.dat"

theorem checked1532 : tested item1532 1879183822560 := by
  constructor <;> decide +kernel

noncomputable def item1534 : Nat → Nat := table64% "c1534.dat"

theorem checked1534 : tested item1534 3705553591872 := by
  constructor <;> decide +kernel

noncomputable def item1535 : Nat → Nat := table64% "c1535.dat"

theorem checked1535 : tested item1535 711425952656 := by
  constructor <;> decide +kernel

noncomputable def item1537 : Nat → Nat := table64% "c1537.dat"

theorem checked1537 : tested item1537 843626417552 := by
  constructor <;> decide +kernel

noncomputable def item1538 : Nat → Nat := table64% "c1538.dat"

theorem checked1538 : tested item1538 2762716917376 := by
  constructor <;> decide +kernel

#print axioms checked1538

end CollatzLocal.Frugal.Gain.Books.Archive
end
