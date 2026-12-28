module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item343 : Nat → Nat := table64% "c0343.dat"

theorem checked343 : tested item343 909180615616 := by
  constructor <;> decide +kernel

noncomputable def item344 : Nat → Nat := table64% "c0344.dat"

theorem checked344 : tested item344 3633502877888 := by
  constructor <;> decide +kernel

noncomputable def item346 : Nat → Nat := table64% "c0346.dat"

theorem checked346 : tested item346 2295887183680 := by
  constructor <;> decide +kernel

noncomputable def item347 : Nat → Nat := table64% "c0347.dat"

theorem checked347 : tested item347 377747947472 := by
  constructor <;> decide +kernel

noncomputable def item349 : Nat → Nat := table64% "c0349.dat"

theorem checked349 : tested item349 1687096747424 := by
  constructor <;> decide +kernel

noncomputable def item350 : Nat → Nat := table64% "c0350.dat"

theorem checked350 : tested item350 7498788360576 := by
  constructor <;> decide +kernel

#print axioms checked350

end CollatzLocal.Frugal.Gain.Books.Archive
end
