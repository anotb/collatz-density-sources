module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1225 : Nat → Nat := table64% "c1225.dat"

theorem checked1225 : tested item1225 3672049718592 := by
  constructor <;> decide +kernel

noncomputable def item1226 : Nat → Nat := table64% "c1226.dat"

theorem checked1226 : tested item1226 1198815590688 := by
  constructor <;> decide +kernel

noncomputable def item1228 : Nat → Nat := table64% "c1228.dat"

theorem checked1228 : tested item1228 2419810212960 := by
  constructor <;> decide +kernel

noncomputable def item1229 : Nat → Nat := table64% "c1229.dat"

theorem checked1229 : tested item1229 1157268132368 := by
  constructor <;> decide +kernel

noncomputable def item1231 : Nat → Nat := table64% "c1231.dat"

theorem checked1231 : tested item1231 699998948784 := by
  constructor <;> decide +kernel

noncomputable def item1232 : Nat → Nat := table64% "c1232.dat"

theorem checked1232 : tested item1232 2442507663232 := by
  constructor <;> decide +kernel

#print axioms checked1232

end CollatzLocal.Frugal.Gain.Books.Archive
end
