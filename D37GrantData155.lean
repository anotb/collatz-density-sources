module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1396 : Nat → Nat := table64% "c1396.dat"

theorem checked1396 : tested item1396 1341590314304 := by
  constructor <;> decide +kernel

noncomputable def item1397 : Nat → Nat := table64% "c1397.dat"

theorem checked1397 : tested item1397 5076961396352 := by
  constructor <;> decide +kernel

noncomputable def item1399 : Nat → Nat := table64% "c1399.dat"

theorem checked1399 : tested item1399 2570051274880 := by
  constructor <;> decide +kernel

noncomputable def item1400 : Nat → Nat := table64% "c1400.dat"

theorem checked1400 : tested item1400 401788521424 := by
  constructor <;> decide +kernel

noncomputable def item1402 : Nat → Nat := table64% "c1402.dat"

theorem checked1402 : tested item1402 1723278095424 := by
  constructor <;> decide +kernel

noncomputable def item1403 : Nat → Nat := table64% "c1403.dat"

theorem checked1403 : tested item1403 10389584315008 := by
  constructor <;> decide +kernel

#print axioms checked1403

end CollatzLocal.Frugal.Gain.Books.Archive
end
