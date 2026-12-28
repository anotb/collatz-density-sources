module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item487 : Nat → Nat := table64% "c0487.dat"

theorem checked487 : tested item487 1861295665760 := by
  constructor <;> decide +kernel

noncomputable def item488 : Nat → Nat := table64% "c0488.dat"

theorem checked488 : tested item488 3442218383296 := by
  constructor <;> decide +kernel

noncomputable def item490 : Nat → Nat := table64% "c0490.dat"

theorem checked490 : tested item490 1823245800960 := by
  constructor <;> decide +kernel

noncomputable def item491 : Nat → Nat := table64% "c0491.dat"

theorem checked491 : tested item491 1064201460512 := by
  constructor <;> decide +kernel

noncomputable def item493 : Nat → Nat := table64% "c0493.dat"

theorem checked493 : tested item493 933102342560 := by
  constructor <;> decide +kernel

noncomputable def item494 : Nat → Nat := table64% "c0494.dat"

theorem checked494 : tested item494 1944237631360 := by
  constructor <;> decide +kernel

#print axioms checked494

end CollatzLocal.Frugal.Gain.Books.Archive
end
