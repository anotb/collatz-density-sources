module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item91 : Nat → Nat := table64% "c0091.dat"

theorem checked91 : tested item91 6009606575104 := by
  constructor <;> decide +kernel

noncomputable def item92 : Nat → Nat := table64% "c0092.dat"

theorem checked92 : tested item92 1502614864992 := by
  constructor <;> decide +kernel

noncomputable def item94 : Nat → Nat := table64% "c0094.dat"

theorem checked94 : tested item94 3412432486016 := by
  constructor <;> decide +kernel

noncomputable def item95 : Nat → Nat := table64% "c0095.dat"

theorem checked95 : tested item95 1328984696672 := by
  constructor <;> decide +kernel

noncomputable def item97 : Nat → Nat := table64% "c0097.dat"

theorem checked97 : tested item97 754344723584 := by
  constructor <;> decide +kernel

noncomputable def item98 : Nat → Nat := table64% "c0098.dat"

theorem checked98 : tested item98 2313761636608 := by
  constructor <;> decide +kernel

#print axioms checked98

end CollatzLocal.Frugal.Gain.Books.Archive
end
