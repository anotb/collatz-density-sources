module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1639 : Nat → Nat := table64% "c1639.dat"

theorem checked1639 : tested item1639 1218393811808 := by
  constructor <;> decide +kernel

noncomputable def item1640 : Nat → Nat := table64% "c1640.dat"

theorem checked1640 : tested item1640 17798525068032 := by
  constructor <;> decide +kernel

noncomputable def item1642 : Nat → Nat := table64% "c1642.dat"

theorem checked1642 : tested item1642 2279886848064 := by
  constructor <;> decide +kernel

noncomputable def item1643 : Nat → Nat := table64% "c1643.dat"

theorem checked1643 : tested item1643 483827585496 := by
  constructor <;> decide +kernel

noncomputable def item1645 : Nat → Nat := table64% "c1645.dat"

theorem checked1645 : tested item1645 1125983136224 := by
  constructor <;> decide +kernel

noncomputable def item1646 : Nat → Nat := table64% "c1646.dat"

theorem checked1646 : tested item1646 5312416324992 := by
  constructor <;> decide +kernel

#print axioms checked1646

end CollatzLocal.Frugal.Gain.Books.Archive
end
