module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1612 : Nat → Nat := table64% "c1612.dat"

theorem checked1612 : tested item1612 1213538177984 := by
  constructor <;> decide +kernel

noncomputable def item1613 : Nat → Nat := table64% "c1613.dat"

theorem checked1613 : tested item1613 3553302665728 := by
  constructor <;> decide +kernel

noncomputable def item1615 : Nat → Nat := table64% "c1615.dat"

theorem checked1615 : tested item1615 3670973950400 := by
  constructor <;> decide +kernel

noncomputable def item1616 : Nat → Nat := table64% "c1616.dat"

theorem checked1616 : tested item1616 459911285184 := by
  constructor <;> decide +kernel

noncomputable def item1618 : Nat → Nat := table64% "c1618.dat"

theorem checked1618 : tested item1618 1319784283040 := by
  constructor <;> decide +kernel

noncomputable def item1619 : Nat → Nat := table64% "c1619.dat"

theorem checked1619 : tested item1619 11143637931904 := by
  constructor <;> decide +kernel

#print axioms checked1619

end CollatzLocal.Frugal.Gain.Books.Archive
end
