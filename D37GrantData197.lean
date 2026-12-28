module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1774 : Nat → Nat := table64% "c1774.dat"

theorem checked1774 : tested item1774 901212188864 := by
  constructor <;> decide +kernel

noncomputable def item1775 : Nat → Nat := table64% "c1775.dat"

theorem checked1775 : tested item1775 2392260746496 := by
  constructor <;> decide +kernel

noncomputable def item1777 : Nat → Nat := table64% "c1777.dat"

theorem checked1777 : tested item1777 9603220265600 := by
  constructor <;> decide +kernel

noncomputable def item1778 : Nat → Nat := table64% "c1778.dat"

theorem checked1778 : tested item1778 502683225248 := by
  constructor <;> decide +kernel

noncomputable def item1780 : Nat → Nat := table64% "c1780.dat"

theorem checked1780 : tested item1780 644060536976 := by
  constructor <;> decide +kernel

noncomputable def item1781 : Nat → Nat := table64% "c1781.dat"

theorem checked1781 : tested item1781 3003022849984 := by
  constructor <;> decide +kernel

#print axioms checked1781

end CollatzLocal.Frugal.Gain.Books.Archive
end
