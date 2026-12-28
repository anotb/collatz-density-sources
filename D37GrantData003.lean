module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item28 : Nat → Nat := table64% "c0028.dat"

theorem checked28 : tested item28 1174605350784 := by
  constructor <;> decide +kernel

noncomputable def item29 : Nat → Nat := table64% "c0029.dat"

theorem checked29 : tested item29 1794107130272 := by
  constructor <;> decide +kernel

noncomputable def item31 : Nat → Nat := table64% "c0031.dat"

theorem checked31 : tested item31 1537121649728 := by
  constructor <;> decide +kernel

noncomputable def item32 : Nat → Nat := table64% "c0032.dat"

theorem checked32 : tested item32 694802682912 := by
  constructor <;> decide +kernel

noncomputable def item34 : Nat → Nat := table64% "c0034.dat"

theorem checked34 : tested item34 2878137892800 := by
  constructor <;> decide +kernel

noncomputable def item35 : Nat → Nat := table64% "c0035.dat"

theorem checked35 : tested item35 765446356304 := by
  constructor <;> decide +kernel

#print axioms checked35

end CollatzLocal.Frugal.Gain.Books.Archive
end
