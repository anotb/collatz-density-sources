module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item847 : Nat → Nat := table64% "c0847.dat"

theorem checked847 : tested item847 2097614574720 := by
  constructor <;> decide +kernel

noncomputable def item848 : Nat → Nat := table64% "c0848.dat"

theorem checked848 : tested item848 1144226015904 := by
  constructor <;> decide +kernel

noncomputable def item850 : Nat → Nat := table64% "c0850.dat"

theorem checked850 : tested item850 5023986022272 := by
  constructor <;> decide +kernel

noncomputable def item851 : Nat → Nat := table64% "c0851.dat"

theorem checked851 : tested item851 715445776384 := by
  constructor <;> decide +kernel

noncomputable def item853 : Nat → Nat := table64% "c0853.dat"

theorem checked853 : tested item853 1241480055744 := by
  constructor <;> decide +kernel

noncomputable def item854 : Nat → Nat := table64% "c0854.dat"

theorem checked854 : tested item854 3074285387008 := by
  constructor <;> decide +kernel

#print axioms checked854

end CollatzLocal.Frugal.Gain.Books.Archive
end
