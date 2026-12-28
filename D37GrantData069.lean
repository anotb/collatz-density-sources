module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item622 : Nat → Nat := table64% "c0622.dat"

theorem checked622 : tested item622 1015788835488 := by
  constructor <;> decide +kernel

noncomputable def item623 : Nat → Nat := table64% "c0623.dat"

theorem checked623 : tested item623 3151921009408 := by
  constructor <;> decide +kernel

noncomputable def item625 : Nat → Nat := table64% "c0625.dat"

theorem checked625 : tested item625 1566222940224 := by
  constructor <;> decide +kernel

noncomputable def item626 : Nat → Nat := table64% "c0626.dat"

theorem checked626 : tested item626 1159736157728 := by
  constructor <;> decide +kernel

noncomputable def item628 : Nat → Nat := table64% "c0628.dat"

theorem checked628 : tested item628 1118391977904 := by
  constructor <;> decide +kernel

noncomputable def item629 : Nat → Nat := table64% "c0629.dat"

theorem checked629 : tested item629 1621097112800 := by
  constructor <;> decide +kernel

#print axioms checked629

end CollatzLocal.Frugal.Gain.Books.Archive
end
