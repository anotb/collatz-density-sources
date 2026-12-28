module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1585 : Nat → Nat := table64% "c1585.dat"

theorem checked1585 : tested item1585 1122913382352 := by
  constructor <;> decide +kernel

noncomputable def item1586 : Nat → Nat := table64% "c1586.dat"

theorem checked1586 : tested item1586 1686529764384 := by
  constructor <;> decide +kernel

noncomputable def item1588 : Nat → Nat := table64% "c1588.dat"

theorem checked1588 : tested item1588 1390559010336 := by
  constructor <;> decide +kernel

noncomputable def item1589 : Nat → Nat := table64% "c1589.dat"

theorem checked1589 : tested item1589 1612712549568 := by
  constructor <;> decide +kernel

noncomputable def item1591 : Nat → Nat := table64% "c1591.dat"

theorem checked1591 : tested item1591 1306206357312 := by
  constructor <;> decide +kernel

noncomputable def item1592 : Nat → Nat := table64% "c1592.dat"

theorem checked1592 : tested item1592 2339615950240 := by
  constructor <;> decide +kernel

#print axioms checked1592

end CollatzLocal.Frugal.Gain.Books.Archive
end
