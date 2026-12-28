module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1729 : Nat → Nat := table64% "c1729.dat"

theorem checked1729 : tested item1729 1831900341536 := by
  constructor <;> decide +kernel

noncomputable def item1730 : Nat → Nat := table64% "c1730.dat"

theorem checked1730 : tested item1730 1283223411360 := by
  constructor <;> decide +kernel

noncomputable def item1732 : Nat → Nat := table64% "c1732.dat"

theorem checked1732 : tested item1732 1566415047360 := by
  constructor <;> decide +kernel

noncomputable def item1733 : Nat → Nat := table64% "c1733.dat"

theorem checked1733 : tested item1733 741259538192 := by
  constructor <;> decide +kernel

noncomputable def item1735 : Nat → Nat := table64% "c1735.dat"

theorem checked1735 : tested item1735 1519584270400 := by
  constructor <;> decide +kernel

noncomputable def item1736 : Nat → Nat := table64% "c1736.dat"

theorem checked1736 : tested item1736 792976953920 := by
  constructor <;> decide +kernel

#print axioms checked1736

end CollatzLocal.Frugal.Gain.Books.Archive
end
