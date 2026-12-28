module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item451 : Nat → Nat := table64% "c0451.dat"

theorem checked451 : tested item451 829366073488 := by
  constructor <;> decide +kernel

noncomputable def item452 : Nat → Nat := table64% "c0452.dat"

theorem checked452 : tested item452 2051226454528 := by
  constructor <;> decide +kernel

noncomputable def item454 : Nat → Nat := table64% "c0454.dat"

theorem checked454 : tested item454 1645950444768 := by
  constructor <;> decide +kernel

noncomputable def item455 : Nat → Nat := table64% "c0455.dat"

theorem checked455 : tested item455 1069422730608 := by
  constructor <;> decide +kernel

noncomputable def item457 : Nat → Nat := table64% "c0457.dat"

theorem checked457 : tested item457 1201350109088 := by
  constructor <;> decide +kernel

noncomputable def item458 : Nat → Nat := table64% "c0458.dat"

theorem checked458 : tested item458 1647787867424 := by
  constructor <;> decide +kernel

#print axioms checked458

end CollatzLocal.Frugal.Gain.Books.Archive
end
