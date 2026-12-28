module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1504 : Nat → Nat := table64% "c1504.dat"

theorem checked1504 : tested item1504 889778699328 := by
  constructor <;> decide +kernel

noncomputable def item1505 : Nat → Nat := table64% "c1505.dat"

theorem checked1505 : tested item1505 2404224226752 := by
  constructor <;> decide +kernel

noncomputable def item1507 : Nat → Nat := table64% "c1507.dat"

theorem checked1507 : tested item1507 1556142226208 := by
  constructor <;> decide +kernel

noncomputable def item1508 : Nat → Nat := table64% "c1508.dat"

theorem checked1508 : tested item1508 556960482976 := by
  constructor <;> decide +kernel

noncomputable def item1510 : Nat → Nat := table64% "c1510.dat"

theorem checked1510 : tested item1510 1024077014864 := by
  constructor <;> decide +kernel

noncomputable def item1511 : Nat → Nat := table64% "c1511.dat"

theorem checked1511 : tested item1511 1202990581920 := by
  constructor <;> decide +kernel

#print axioms checked1511

end CollatzLocal.Frugal.Gain.Books.Archive
end
