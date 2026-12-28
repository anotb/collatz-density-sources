module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1549 : Nat → Nat := table64% "c1549.dat"

theorem checked1549 : tested item1549 4535922032320 := by
  constructor <;> decide +kernel

noncomputable def item1550 : Nat → Nat := table64% "c1550.dat"

theorem checked1550 : tested item1550 1580296911296 := by
  constructor <;> decide +kernel

noncomputable def item1552 : Nat → Nat := table64% "c1552.dat"

theorem checked1552 : tested item1552 4030573373376 := by
  constructor <;> decide +kernel

noncomputable def item1553 : Nat → Nat := table64% "c1553.dat"

theorem checked1553 : tested item1553 1771222625600 := by
  constructor <;> decide +kernel

noncomputable def item1555 : Nat → Nat := table64% "c1555.dat"

theorem checked1555 : tested item1555 676569064752 := by
  constructor <;> decide +kernel

noncomputable def item1556 : Nat → Nat := table64% "c1556.dat"

theorem checked1556 : tested item1556 3492945478336 := by
  constructor <;> decide +kernel

#print axioms checked1556

end CollatzLocal.Frugal.Gain.Books.Archive
end
