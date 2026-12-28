module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item514 : Nat → Nat := table64% "c0514.dat"

theorem checked514 : tested item514 1839776527200 := by
  constructor <;> decide +kernel

noncomputable def item515 : Nat → Nat := table64% "c0515.dat"

theorem checked515 : tested item515 1283845626368 := by
  constructor <;> decide +kernel

noncomputable def item517 : Nat → Nat := table64% "c0517.dat"

theorem checked517 : tested item517 2149260552800 := by
  constructor <;> decide +kernel

noncomputable def item518 : Nat → Nat := table64% "c0518.dat"

theorem checked518 : tested item518 765584538768 := by
  constructor <;> decide +kernel

noncomputable def item520 : Nat → Nat := table64% "c0520.dat"

theorem checked520 : tested item520 1273685419232 := by
  constructor <;> decide +kernel

noncomputable def item521 : Nat → Nat := table64% "c0521.dat"

theorem checked521 : tested item521 817670565344 := by
  constructor <;> decide +kernel

#print axioms checked521

end CollatzLocal.Frugal.Gain.Books.Archive
end
