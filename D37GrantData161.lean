module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1450 : Nat → Nat := table64% "c1450.dat"

theorem checked1450 : tested item1450 977836496208 := by
  constructor <;> decide +kernel

noncomputable def item1451 : Nat → Nat := table64% "c1451.dat"

theorem checked1451 : tested item1451 3086495723776 := by
  constructor <;> decide +kernel

noncomputable def item1453 : Nat → Nat := table64% "c1453.dat"

theorem checked1453 : tested item1453 5594878645952 := by
  constructor <;> decide +kernel

noncomputable def item1454 : Nat → Nat := table64% "c1454.dat"

theorem checked1454 : tested item1454 466462482232 := by
  constructor <;> decide +kernel

noncomputable def item1456 : Nat → Nat := table64% "c1456.dat"

theorem checked1456 : tested item1456 1053624888160 := by
  constructor <;> decide +kernel

noncomputable def item1457 : Nat → Nat := table64% "c1457.dat"

theorem checked1457 : tested item1457 17853395184128 := by
  constructor <;> decide +kernel

#print axioms checked1457

end CollatzLocal.Frugal.Gain.Books.Archive
end
