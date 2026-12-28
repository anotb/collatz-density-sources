module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2053 : Nat → Nat := table64% "c2053.dat"

theorem checked2053 : tested item2053 1425142421536 := by
  constructor <;> decide +kernel

noncomputable def item2054 : Nat → Nat := table64% "c2054.dat"

theorem checked2054 : tested item2054 1590816447456 := by
  constructor <;> decide +kernel

noncomputable def item2056 : Nat → Nat := table64% "c2056.dat"

theorem checked2056 : tested item2056 2707848965696 := by
  constructor <;> decide +kernel

noncomputable def item2057 : Nat → Nat := table64% "c2057.dat"

theorem checked2057 : tested item2057 684237379408 := by
  constructor <;> decide +kernel

noncomputable def item2059 : Nat → Nat := table64% "c2059.dat"

theorem checked2059 : tested item2059 880566494464 := by
  constructor <;> decide +kernel

noncomputable def item2060 : Nat → Nat := table64% "c2060.dat"

theorem checked2060 : tested item2060 988164941024 := by
  constructor <;> decide +kernel

#print axioms checked2060

end CollatzLocal.Frugal.Gain.Books.Archive
end
