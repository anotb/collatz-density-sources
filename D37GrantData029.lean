module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item262 : Nat → Nat := table64% "c0262.dat"

theorem checked262 : tested item262 1913885376352 := by
  constructor <;> decide +kernel

noncomputable def item263 : Nat → Nat := table64% "c0263.dat"

theorem checked263 : tested item263 6642809676032 := by
  constructor <;> decide +kernel

noncomputable def item265 : Nat → Nat := table64% "c0265.dat"

theorem checked265 : tested item265 1596237712736 := by
  constructor <;> decide +kernel

noncomputable def item266 : Nat → Nat := table64% "c0266.dat"

theorem checked266 : tested item266 613665717936 := by
  constructor <;> decide +kernel

noncomputable def item268 : Nat → Nat := table64% "c0268.dat"

theorem checked268 : tested item268 1398985721472 := by
  constructor <;> decide +kernel

noncomputable def item269 : Nat → Nat := table64% "c0269.dat"

theorem checked269 : tested item269 3956351080768 := by
  constructor <;> decide +kernel

#print axioms checked269

end CollatzLocal.Frugal.Gain.Books.Archive
end
