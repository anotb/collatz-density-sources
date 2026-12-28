module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item604 : Nat → Nat := table64% "c0604.dat"

theorem checked604 : tested item604 2626512604608 := by
  constructor <;> decide +kernel

noncomputable def item605 : Nat → Nat := table64% "c0605.dat"

theorem checked605 : tested item605 2307370282624 := by
  constructor <;> decide +kernel

noncomputable def item607 : Nat → Nat := table64% "c0607.dat"

theorem checked607 : tested item607 6583231069184 := by
  constructor <;> decide +kernel

noncomputable def item608 : Nat → Nat := table64% "c0608.dat"

theorem checked608 : tested item608 576728139968 := by
  constructor <;> decide +kernel

noncomputable def item610 : Nat → Nat := table64% "c0610.dat"

theorem checked610 : tested item610 1274539756256 := by
  constructor <;> decide +kernel

noncomputable def item611 : Nat → Nat := table64% "c0611.dat"

theorem checked611 : tested item611 4117874084672 := by
  constructor <;> decide +kernel

#print axioms checked611

end CollatzLocal.Frugal.Gain.Books.Archive
end
