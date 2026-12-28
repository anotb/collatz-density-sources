module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1126 : Nat → Nat := table64% "c1126.dat"

theorem checked1126 : tested item1126 984992984672 := by
  constructor <;> decide +kernel

noncomputable def item1127 : Nat → Nat := table64% "c1127.dat"

theorem checked1127 : tested item1127 2969896829824 := by
  constructor <;> decide +kernel

noncomputable def item1129 : Nat → Nat := table64% "c1129.dat"

theorem checked1129 : tested item1129 2410136431936 := by
  constructor <;> decide +kernel

noncomputable def item1130 : Nat → Nat := table64% "c1130.dat"

theorem checked1130 : tested item1130 412127776368 := by
  constructor <;> decide +kernel

noncomputable def item1132 : Nat → Nat := table64% "c1132.dat"

theorem checked1132 : tested item1132 2025381001696 := by
  constructor <;> decide +kernel

noncomputable def item1133 : Nat → Nat := table64% "c1133.dat"

theorem checked1133 : tested item1133 5128081174912 := by
  constructor <;> decide +kernel

#print axioms checked1133

end CollatzLocal.Frugal.Gain.Books.Archive
end
