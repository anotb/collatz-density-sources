module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1711 : Nat → Nat := table64% "c1711.dat"

theorem checked1711 : tested item1711 3002202122368 := by
  constructor <;> decide +kernel

noncomputable def item1712 : Nat → Nat := table64% "c1712.dat"

theorem checked1712 : tested item1712 1466596795808 := by
  constructor <;> decide +kernel

noncomputable def item1714 : Nat → Nat := table64% "c1714.dat"

theorem checked1714 : tested item1714 2649763166528 := by
  constructor <;> decide +kernel

noncomputable def item1715 : Nat → Nat := table64% "c1715.dat"

theorem checked1715 : tested item1715 814209738512 := by
  constructor <;> decide +kernel

noncomputable def item1717 : Nat → Nat := table64% "c1717.dat"

theorem checked1717 : tested item1717 1242670223648 := by
  constructor <;> decide +kernel

noncomputable def item1718 : Nat → Nat := table64% "c1718.dat"

theorem checked1718 : tested item1718 3448244731840 := by
  constructor <;> decide +kernel

#print axioms checked1718

end CollatzLocal.Frugal.Gain.Books.Archive
end
