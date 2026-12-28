module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2116 : Nat → Nat := table64% "c2116.dat"

theorem checked2116 : tested item2116 2248535108992 := by
  constructor <;> decide +kernel

noncomputable def item2117 : Nat → Nat := table64% "c2117.dat"

theorem checked2117 : tested item2117 1986700385664 := by
  constructor <;> decide +kernel

noncomputable def item2119 : Nat → Nat := table64% "c2119.dat"

theorem checked2119 : tested item2119 9825265608192 := by
  constructor <;> decide +kernel

noncomputable def item2120 : Nat → Nat := table64% "c2120.dat"

theorem checked2120 : tested item2120 794278462112 := by
  constructor <;> decide +kernel

noncomputable def item2122 : Nat → Nat := table64% "c2122.dat"

theorem checked2122 : tested item2122 632720171248 := by
  constructor <;> decide +kernel

noncomputable def item2123 : Nat → Nat := table64% "c2123.dat"

theorem checked2123 : tested item2123 1929660473568 := by
  constructor <;> decide +kernel

#print axioms checked2123

end CollatzLocal.Frugal.Gain.Books.Archive
end
