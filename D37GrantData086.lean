module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item775 : Nat → Nat := table64% "c0775.dat"

theorem checked775 : tested item775 920914771456 := by
  constructor <;> decide +kernel

noncomputable def item776 : Nat → Nat := table64% "c0776.dat"

theorem checked776 : tested item776 2581377356288 := by
  constructor <;> decide +kernel

noncomputable def item778 : Nat → Nat := table64% "c0778.dat"

theorem checked778 : tested item778 2173592163296 := by
  constructor <;> decide +kernel

noncomputable def item779 : Nat → Nat := table64% "c0779.dat"

theorem checked779 : tested item779 588375612432 := by
  constructor <;> decide +kernel

noncomputable def item781 : Nat → Nat := table64% "c0781.dat"

theorem checked781 : tested item781 974604407024 := by
  constructor <;> decide +kernel

noncomputable def item782 : Nat → Nat := table64% "c0782.dat"

theorem checked782 : tested item782 1396214826624 := by
  constructor <;> decide +kernel

#print axioms checked782

end CollatzLocal.Frugal.Gain.Books.Archive
end
