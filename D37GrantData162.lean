module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1459 : Nat → Nat := table64% "c1459.dat"

theorem checked1459 : tested item1459 1402119363936 := by
  constructor <;> decide +kernel

noncomputable def item1460 : Nat → Nat := table64% "c1460.dat"

theorem checked1460 : tested item1460 2868803358528 := by
  constructor <;> decide +kernel

noncomputable def item1462 : Nat → Nat := table64% "c1462.dat"

theorem checked1462 : tested item1462 1761820596352 := by
  constructor <;> decide +kernel

noncomputable def item1463 : Nat → Nat := table64% "c1463.dat"

theorem checked1463 : tested item1463 967323715568 := by
  constructor <;> decide +kernel

noncomputable def item1465 : Nat → Nat := table64% "c1465.dat"

theorem checked1465 : tested item1465 1151508325520 := by
  constructor <;> decide +kernel

noncomputable def item1466 : Nat → Nat := table64% "c1466.dat"

theorem checked1466 : tested item1466 3059004043840 := by
  constructor <;> decide +kernel

#print axioms checked1466

end CollatzLocal.Frugal.Gain.Books.Archive
end
