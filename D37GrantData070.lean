module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item631 : Nat → Nat := table64% "c0631.dat"

theorem checked631 : tested item631 1649348521824 := by
  constructor <;> decide +kernel

noncomputable def item632 : Nat → Nat := table64% "c0632.dat"

theorem checked632 : tested item632 1317362044864 := by
  constructor <;> decide +kernel

noncomputable def item634 : Nat → Nat := table64% "c0634.dat"

theorem checked634 : tested item634 2782328036352 := by
  constructor <;> decide +kernel

noncomputable def item635 : Nat → Nat := table64% "c0635.dat"

theorem checked635 : tested item635 639577568112 := by
  constructor <;> decide +kernel

noncomputable def item637 : Nat → Nat := table64% "c0637.dat"

theorem checked637 : tested item637 1138053105824 := by
  constructor <;> decide +kernel

noncomputable def item638 : Nat → Nat := table64% "c0638.dat"

theorem checked638 : tested item638 8543493636352 := by
  constructor <;> decide +kernel

#print axioms checked638

end CollatzLocal.Frugal.Gain.Books.Archive
end
