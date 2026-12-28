module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1630 : Nat → Nat := table64% "c1630.dat"

theorem checked1630 : tested item1630 2527383965568 := by
  constructor <;> decide +kernel

noncomputable def item1631 : Nat → Nat := table64% "c1631.dat"

theorem checked1631 : tested item1631 1544635051200 := by
  constructor <;> decide +kernel

noncomputable def item1633 : Nat → Nat := table64% "c1633.dat"

theorem checked1633 : tested item1633 6019336975232 := by
  constructor <;> decide +kernel

noncomputable def item1634 : Nat → Nat := table64% "c1634.dat"

theorem checked1634 : tested item1634 1083632719856 := by
  constructor <;> decide +kernel

noncomputable def item1636 : Nat → Nat := table64% "c1636.dat"

theorem checked1636 : tested item1636 1143588542096 := by
  constructor <;> decide +kernel

noncomputable def item1637 : Nat → Nat := table64% "c1637.dat"

theorem checked1637 : tested item1637 3556465813440 := by
  constructor <;> decide +kernel

#print axioms checked1637

end CollatzLocal.Frugal.Gain.Books.Archive
end
