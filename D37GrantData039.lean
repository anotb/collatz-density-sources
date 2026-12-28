module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item352 : Nat → Nat := table64% "c0352.dat"

theorem checked352 : tested item352 1264897025632 := by
  constructor <;> decide +kernel

noncomputable def item353 : Nat → Nat := table64% "c0353.dat"

theorem checked353 : tested item353 1481879385120 := by
  constructor <;> decide +kernel

noncomputable def item355 : Nat → Nat := table64% "c0355.dat"

theorem checked355 : tested item355 1523509146784 := by
  constructor <;> decide +kernel

noncomputable def item356 : Nat → Nat := table64% "c0356.dat"

theorem checked356 : tested item356 976489978880 := by
  constructor <;> decide +kernel

noncomputable def item358 : Nat → Nat := table64% "c0358.dat"

theorem checked358 : tested item358 901134655824 := by
  constructor <;> decide +kernel

noncomputable def item359 : Nat → Nat := table64% "c0359.dat"

theorem checked359 : tested item359 1014355305056 := by
  constructor <;> decide +kernel

#print axioms checked359

end CollatzLocal.Frugal.Gain.Books.Archive
end
