module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item478 : Nat → Nat := table64% "c0478.dat"

theorem checked478 : tested item478 1182951402048 := by
  constructor <;> decide +kernel

noncomputable def item479 : Nat → Nat := table64% "c0479.dat"

theorem checked479 : tested item479 9853265292672 := by
  constructor <;> decide +kernel

noncomputable def item481 : Nat → Nat := table64% "c0481.dat"

theorem checked481 : tested item481 3256559151616 := by
  constructor <;> decide +kernel

noncomputable def item482 : Nat → Nat := table64% "c0482.dat"

theorem checked482 : tested item482 485071984784 := by
  constructor <;> decide +kernel

noncomputable def item484 : Nat → Nat := table64% "c0484.dat"

theorem checked484 : tested item484 1956607036448 := by
  constructor <;> decide +kernel

noncomputable def item485 : Nat → Nat := table64% "c0485.dat"

theorem checked485 : tested item485 4843223626560 := by
  constructor <;> decide +kernel

#print axioms checked485

end CollatzLocal.Frugal.Gain.Books.Archive
end
