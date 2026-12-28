module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1990 : Nat → Nat := table64% "c1990.dat"

theorem checked1990 : tested item1990 837241178032 := by
  constructor <;> decide +kernel

noncomputable def item1991 : Nat → Nat := table64% "c1991.dat"

theorem checked1991 : tested item1991 4102988232832 := by
  constructor <;> decide +kernel

noncomputable def item1993 : Nat → Nat := table64% "c1993.dat"

theorem checked1993 : tested item1993 1456646031296 := by
  constructor <;> decide +kernel

noncomputable def item1994 : Nat → Nat := table64% "c1994.dat"

theorem checked1994 : tested item1994 735330298896 := by
  constructor <;> decide +kernel

noncomputable def item1996 : Nat → Nat := table64% "c1996.dat"

theorem checked1996 : tested item1996 1124236483392 := by
  constructor <;> decide +kernel

noncomputable def item1997 : Nat → Nat := table64% "c1997.dat"

theorem checked1997 : tested item1997 1329129310880 := by
  constructor <;> decide +kernel

#print axioms checked1997

end CollatzLocal.Frugal.Gain.Books.Archive
end
