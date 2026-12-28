module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item523 : Nat → Nat := table64% "c0523.dat"

theorem checked523 : tested item523 1224646837184 := by
  constructor <;> decide +kernel

noncomputable def item524 : Nat → Nat := table64% "c0524.dat"

theorem checked524 : tested item524 3442680928832 := by
  constructor <;> decide +kernel

noncomputable def item526 : Nat → Nat := table64% "c0526.dat"

theorem checked526 : tested item526 4543257569408 := by
  constructor <;> decide +kernel

noncomputable def item527 : Nat → Nat := table64% "c0527.dat"

theorem checked527 : tested item527 1034198373920 := by
  constructor <;> decide +kernel

noncomputable def item529 : Nat → Nat := table64% "c0529.dat"

theorem checked529 : tested item529 1104884089824 := by
  constructor <;> decide +kernel

noncomputable def item530 : Nat → Nat := table64% "c0530.dat"

theorem checked530 : tested item530 2279441110976 := by
  constructor <;> decide +kernel

#print axioms checked530

end CollatzLocal.Frugal.Gain.Books.Archive
end
