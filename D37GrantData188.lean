module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1693 : Nat → Nat := table64% "c1693.dat"

theorem checked1693 : tested item1693 922785535536 := by
  constructor <;> decide +kernel

noncomputable def item1694 : Nat → Nat := table64% "c1694.dat"

theorem checked1694 : tested item1694 3805880980160 := by
  constructor <;> decide +kernel

noncomputable def item1696 : Nat → Nat := table64% "c1696.dat"

theorem checked1696 : tested item1696 2006978631488 := by
  constructor <;> decide +kernel

noncomputable def item1697 : Nat → Nat := table64% "c1697.dat"

theorem checked1697 : tested item1697 790888047712 := by
  constructor <;> decide +kernel

noncomputable def item1699 : Nat → Nat := table64% "c1699.dat"

theorem checked1699 : tested item1699 1412811416800 := by
  constructor <;> decide +kernel

noncomputable def item1700 : Nat → Nat := table64% "c1700.dat"

theorem checked1700 : tested item1700 7963269225344 := by
  constructor <;> decide +kernel

#print axioms checked1700

end CollatzLocal.Frugal.Gain.Books.Archive
end
