module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item991 : Nat → Nat := table64% "c0991.dat"

theorem checked991 : tested item991 2888616346560 := by
  constructor <;> decide +kernel

noncomputable def item992 : Nat → Nat := table64% "c0992.dat"

theorem checked992 : tested item992 10204076297856 := by
  constructor <;> decide +kernel

noncomputable def item994 : Nat → Nat := table64% "c0994.dat"

theorem checked994 : tested item994 1671426848576 := by
  constructor <;> decide +kernel

noncomputable def item995 : Nat → Nat := table64% "c0995.dat"

theorem checked995 : tested item995 479044004544 := by
  constructor <;> decide +kernel

noncomputable def item997 : Nat → Nat := table64% "c0997.dat"

theorem checked997 : tested item997 1076672951968 := by
  constructor <;> decide +kernel

noncomputable def item998 : Nat → Nat := table64% "c0998.dat"

theorem checked998 : tested item998 3205747663744 := by
  constructor <;> decide +kernel

#print axioms checked998

end CollatzLocal.Frugal.Gain.Books.Archive
end
