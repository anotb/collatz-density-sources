module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item730 : Nat → Nat := table64% "c0730.dat"

theorem checked730 : tested item730 1751093139424 := by
  constructor <;> decide +kernel

noncomputable def item731 : Nat → Nat := table64% "c0731.dat"

theorem checked731 : tested item731 2277237781536 := by
  constructor <;> decide +kernel

noncomputable def item733 : Nat → Nat := table64% "c0733.dat"

theorem checked733 : tested item733 2045541532768 := by
  constructor <;> decide +kernel

noncomputable def item734 : Nat → Nat := table64% "c0734.dat"

theorem checked734 : tested item734 1135836437536 := by
  constructor <;> decide +kernel

noncomputable def item736 : Nat → Nat := table64% "c0736.dat"

theorem checked736 : tested item736 881738078544 := by
  constructor <;> decide +kernel

noncomputable def item737 : Nat → Nat := table64% "c0737.dat"

theorem checked737 : tested item737 2199217766592 := by
  constructor <;> decide +kernel

#print axioms checked737

end CollatzLocal.Frugal.Gain.Books.Archive
end
