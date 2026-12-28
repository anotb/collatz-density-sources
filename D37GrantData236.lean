module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2125 : Nat → Nat := table64% "c2125.dat"

theorem checked2125 : tested item2125 829749524544 := by
  constructor <;> decide +kernel

noncomputable def item2126 : Nat → Nat := table64% "c2126.dat"

theorem checked2126 : tested item2126 7533922050304 := by
  constructor <;> decide +kernel

noncomputable def item2128 : Nat → Nat := table64% "c2128.dat"

theorem checked2128 : tested item2128 3398740045568 := by
  constructor <;> decide +kernel

noncomputable def item2129 : Nat → Nat := table64% "c2129.dat"

theorem checked2129 : tested item2129 398036012472 := by
  constructor <;> decide +kernel

noncomputable def item2131 : Nat → Nat := table64% "c2131.dat"

theorem checked2131 : tested item2131 1517166175104 := by
  constructor <;> decide +kernel

noncomputable def item2132 : Nat → Nat := table64% "c2132.dat"

theorem checked2132 : tested item2132 5879186201344 := by
  constructor <;> decide +kernel

#print axioms checked2132

end CollatzLocal.Frugal.Gain.Books.Archive
end
