module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item496 : Nat → Nat := table64% "c0496.dat"

theorem checked496 : tested item496 5591672884480 := by
  constructor <;> decide +kernel

noncomputable def item497 : Nat → Nat := table64% "c0497.dat"

theorem checked497 : tested item497 1249334313888 := by
  constructor <;> decide +kernel

noncomputable def item499 : Nat → Nat := table64% "c0499.dat"

theorem checked499 : tested item499 1993035714560 := by
  constructor <;> decide +kernel

noncomputable def item500 : Nat → Nat := table64% "c0500.dat"

theorem checked500 : tested item500 1776123529856 := by
  constructor <;> decide +kernel

noncomputable def item502 : Nat → Nat := table64% "c0502.dat"

theorem checked502 : tested item502 967000189728 := by
  constructor <;> decide +kernel

noncomputable def item503 : Nat → Nat := table64% "c0503.dat"

theorem checked503 : tested item503 2525805999360 := by
  constructor <;> decide +kernel

#print axioms checked503

end CollatzLocal.Frugal.Gain.Books.Archive
end
