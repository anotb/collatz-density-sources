module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1342 : Nat → Nat := table64% "c1342.dat"

theorem checked1342 : tested item1342 727990483152 := by
  constructor <;> decide +kernel

noncomputable def item1343 : Nat → Nat := table64% "c1343.dat"

theorem checked1343 : tested item1343 2099682349536 := by
  constructor <;> decide +kernel

noncomputable def item1345 : Nat → Nat := table64% "c1345.dat"

theorem checked1345 : tested item1345 1413376851072 := by
  constructor <;> decide +kernel

noncomputable def item1346 : Nat → Nat := table64% "c1346.dat"

theorem checked1346 : tested item1346 887566913696 := by
  constructor <;> decide +kernel

noncomputable def item1348 : Nat → Nat := table64% "c1348.dat"

theorem checked1348 : tested item1348 757079745440 := by
  constructor <;> decide +kernel

noncomputable def item1349 : Nat → Nat := table64% "c1349.dat"

theorem checked1349 : tested item1349 2292389743648 := by
  constructor <;> decide +kernel

#print axioms checked1349

end CollatzLocal.Frugal.Gain.Books.Archive
end
