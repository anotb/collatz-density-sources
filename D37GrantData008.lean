module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item73 : Nat → Nat := table64% "c0073.dat"

theorem checked73 : tested item73 711792360592 := by
  constructor <;> decide +kernel

noncomputable def item74 : Nat → Nat := table64% "c0074.dat"

theorem checked74 : tested item74 2650644611776 := by
  constructor <;> decide +kernel

noncomputable def item76 : Nat → Nat := table64% "c0076.dat"

theorem checked76 : tested item76 2967687840384 := by
  constructor <;> decide +kernel

noncomputable def item77 : Nat → Nat := table64% "c0077.dat"

theorem checked77 : tested item77 928792262352 := by
  constructor <;> decide +kernel

noncomputable def item79 : Nat → Nat := table64% "c0079.dat"

theorem checked79 : tested item79 1124901701568 := by
  constructor <;> decide +kernel

noncomputable def item80 : Nat → Nat := table64% "c0080.dat"

theorem checked80 : tested item80 1884011487328 := by
  constructor <;> decide +kernel

#print axioms checked80

end CollatzLocal.Frugal.Gain.Books.Archive
end
