module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item289 : Nat → Nat := table64% "c0289.dat"

theorem checked289 : tested item289 706815194032 := by
  constructor <;> decide +kernel

noncomputable def item290 : Nat → Nat := table64% "c0290.dat"

theorem checked290 : tested item290 2341012539840 := by
  constructor <;> decide +kernel

noncomputable def item292 : Nat → Nat := table64% "c0292.dat"

theorem checked292 : tested item292 1262922828128 := by
  constructor <;> decide +kernel

noncomputable def item293 : Nat → Nat := table64% "c0293.dat"

theorem checked293 : tested item293 733033119984 := by
  constructor <;> decide +kernel

noncomputable def item295 : Nat → Nat := table64% "c0295.dat"

theorem checked295 : tested item295 940777335008 := by
  constructor <;> decide +kernel

noncomputable def item296 : Nat → Nat := table64% "c0296.dat"

theorem checked296 : tested item296 2135746427168 := by
  constructor <;> decide +kernel

#print axioms checked296

end CollatzLocal.Frugal.Gain.Books.Archive
end
