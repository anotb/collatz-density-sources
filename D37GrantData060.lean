module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item541 : Nat → Nat := table64% "c0541.dat"

theorem checked541 : tested item541 949905482672 := by
  constructor <;> decide +kernel

noncomputable def item542 : Nat → Nat := table64% "c0542.dat"

theorem checked542 : tested item542 3788753314432 := by
  constructor <;> decide +kernel

noncomputable def item544 : Nat → Nat := table64% "c0544.dat"

theorem checked544 : tested item544 2202768256608 := by
  constructor <;> decide +kernel

noncomputable def item545 : Nat → Nat := table64% "c0545.dat"

theorem checked545 : tested item545 1868409129824 := by
  constructor <;> decide +kernel

noncomputable def item547 : Nat → Nat := table64% "c0547.dat"

theorem checked547 : tested item547 931610985264 := by
  constructor <;> decide +kernel

noncomputable def item548 : Nat → Nat := table64% "c0548.dat"

theorem checked548 : tested item548 1245612802336 := by
  constructor <;> decide +kernel

#print axioms checked548

end CollatzLocal.Frugal.Gain.Books.Archive
end
