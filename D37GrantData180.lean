module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1621 : Nat → Nat := table64% "c1621.dat"

theorem checked1621 : tested item1621 1215583174336 := by
  constructor <;> decide +kernel

noncomputable def item1622 : Nat → Nat := table64% "c1622.dat"

theorem checked1622 : tested item1622 2470421755008 := by
  constructor <;> decide +kernel

noncomputable def item1624 : Nat → Nat := table64% "c1624.dat"

theorem checked1624 : tested item1624 1335090525536 := by
  constructor <;> decide +kernel

noncomputable def item1625 : Nat → Nat := table64% "c1625.dat"

theorem checked1625 : tested item1625 2250495443008 := by
  constructor <;> decide +kernel

noncomputable def item1627 : Nat → Nat := table64% "c1627.dat"

theorem checked1627 : tested item1627 891745780240 := by
  constructor <;> decide +kernel

noncomputable def item1628 : Nat → Nat := table64% "c1628.dat"

theorem checked1628 : tested item1628 2030605842688 := by
  constructor <;> decide +kernel

#print axioms checked1628

end CollatzLocal.Frugal.Gain.Books.Archive
end
