module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1576 : Nat → Nat := table64% "c1576.dat"

theorem checked1576 : tested item1576 1885702749888 := by
  constructor <;> decide +kernel

noncomputable def item1577 : Nat → Nat := table64% "c1577.dat"

theorem checked1577 : tested item1577 1115954583744 := by
  constructor <;> decide +kernel

noncomputable def item1579 : Nat → Nat := table64% "c1579.dat"

theorem checked1579 : tested item1579 7532729041664 := by
  constructor <;> decide +kernel

noncomputable def item1580 : Nat → Nat := table64% "c1580.dat"

theorem checked1580 : tested item1580 835057282928 := by
  constructor <;> decide +kernel

noncomputable def item1582 : Nat → Nat := table64% "c1582.dat"

theorem checked1582 : tested item1582 1056778690688 := by
  constructor <;> decide +kernel

noncomputable def item1583 : Nat → Nat := table64% "c1583.dat"

theorem checked1583 : tested item1583 2155750110208 := by
  constructor <;> decide +kernel

#print axioms checked1583

end CollatzLocal.Frugal.Gain.Books.Archive
end
