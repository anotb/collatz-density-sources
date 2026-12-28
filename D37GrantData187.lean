module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1684 : Nat → Nat := table64% "c1684.dat"

theorem checked1684 : tested item1684 1600434086816 := by
  constructor <;> decide +kernel

noncomputable def item1685 : Nat → Nat := table64% "c1685.dat"

theorem checked1685 : tested item1685 1280221584800 := by
  constructor <;> decide +kernel

noncomputable def item1687 : Nat → Nat := table64% "c1687.dat"

theorem checked1687 : tested item1687 2355251754048 := by
  constructor <;> decide +kernel

noncomputable def item1688 : Nat → Nat := table64% "c1688.dat"

theorem checked1688 : tested item1688 820118802864 := by
  constructor <;> decide +kernel

noncomputable def item1690 : Nat → Nat := table64% "c1690.dat"

theorem checked1690 : tested item1690 751964900688 := by
  constructor <;> decide +kernel

noncomputable def item1691 : Nat → Nat := table64% "c1691.dat"

theorem checked1691 : tested item1691 3645207010816 := by
  constructor <;> decide +kernel

#print axioms checked1691

end CollatzLocal.Frugal.Gain.Books.Archive
end
