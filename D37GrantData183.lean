module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1648 : Nat → Nat := table64% "c1648.dat"

theorem checked1648 : tested item1648 1725940914368 := by
  constructor <;> decide +kernel

noncomputable def item1649 : Nat → Nat := table64% "c1649.dat"

theorem checked1649 : tested item1649 1329040429024 := by
  constructor <;> decide +kernel

noncomputable def item1651 : Nat → Nat := table64% "c1651.dat"

theorem checked1651 : tested item1651 1509772097888 := by
  constructor <;> decide +kernel

noncomputable def item1652 : Nat → Nat := table64% "c1652.dat"

theorem checked1652 : tested item1652 711994570128 := by
  constructor <;> decide +kernel

noncomputable def item1654 : Nat → Nat := table64% "c1654.dat"

theorem checked1654 : tested item1654 717475290752 := by
  constructor <;> decide +kernel

noncomputable def item1655 : Nat → Nat := table64% "c1655.dat"

theorem checked1655 : tested item1655 1103370277536 := by
  constructor <;> decide +kernel

#print axioms checked1655

end CollatzLocal.Frugal.Gain.Books.Archive
end
