module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item739 : Nat → Nat := table64% "c0739.dat"

theorem checked739 : tested item739 1965093532352 := by
  constructor <;> decide +kernel

noncomputable def item740 : Nat → Nat := table64% "c0740.dat"

theorem checked740 : tested item740 1287005060320 := by
  constructor <;> decide +kernel

noncomputable def item742 : Nat → Nat := table64% "c0742.dat"

theorem checked742 : tested item742 2368624920192 := by
  constructor <;> decide +kernel

noncomputable def item743 : Nat → Nat := table64% "c0743.dat"

theorem checked743 : tested item743 771691982048 := by
  constructor <;> decide +kernel

noncomputable def item745 : Nat → Nat := table64% "c0745.dat"

theorem checked745 : tested item745 655899873648 := by
  constructor <;> decide +kernel

noncomputable def item746 : Nat → Nat := table64% "c0746.dat"

theorem checked746 : tested item746 1855861055296 := by
  constructor <;> decide +kernel

#print axioms checked746

end CollatzLocal.Frugal.Gain.Books.Archive
end
