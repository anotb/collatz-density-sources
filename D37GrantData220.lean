module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1981 : Nat → Nat := table64% "c1981.dat"

theorem checked1981 : tested item1981 1426980954656 := by
  constructor <;> decide +kernel

noncomputable def item1982 : Nat → Nat := table64% "c1982.dat"

theorem checked1982 : tested item1982 5357005036864 := by
  constructor <;> decide +kernel

noncomputable def item1984 : Nat → Nat := table64% "c1984.dat"

theorem checked1984 : tested item1984 3584384576960 := by
  constructor <;> decide +kernel

noncomputable def item1985 : Nat → Nat := table64% "c1985.dat"

theorem checked1985 : tested item1985 1233339086176 := by
  constructor <;> decide +kernel

noncomputable def item1987 : Nat → Nat := table64% "c1987.dat"

theorem checked1987 : tested item1987 759493426992 := by
  constructor <;> decide +kernel

noncomputable def item1988 : Nat → Nat := table64% "c1988.dat"

theorem checked1988 : tested item1988 2712336198848 := by
  constructor <;> decide +kernel

#print axioms checked1988

end CollatzLocal.Frugal.Gain.Books.Archive
end
