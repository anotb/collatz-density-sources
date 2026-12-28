module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2026 : Nat → Nat := table64% "c2026.dat"

theorem checked2026 : tested item2026 1607134882496 := by
  constructor <;> decide +kernel

noncomputable def item2027 : Nat → Nat := table64% "c2027.dat"

theorem checked2027 : tested item2027 1894962822048 := by
  constructor <;> decide +kernel

noncomputable def item2029 : Nat → Nat := table64% "c2029.dat"

theorem checked2029 : tested item2029 1521969932192 := by
  constructor <;> decide +kernel

noncomputable def item2030 : Nat → Nat := table64% "c2030.dat"

theorem checked2030 : tested item2030 912299243456 := by
  constructor <;> decide +kernel

noncomputable def item2032 : Nat → Nat := table64% "c2032.dat"

theorem checked2032 : tested item2032 724648282160 := by
  constructor <;> decide +kernel

noncomputable def item2033 : Nat → Nat := table64% "c2033.dat"

theorem checked2033 : tested item2033 1320040515584 := by
  constructor <;> decide +kernel

#print axioms checked2033

end CollatzLocal.Frugal.Gain.Books.Archive
end
