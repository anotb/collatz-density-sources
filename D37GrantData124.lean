module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1117 : Nat → Nat := table64% "c1117.dat"

theorem checked1117 : tested item1117 1548036712896 := by
  constructor <;> decide +kernel

noncomputable def item1118 : Nat → Nat := table64% "c1118.dat"

theorem checked1118 : tested item1118 1072421436384 := by
  constructor <;> decide +kernel

noncomputable def item1120 : Nat → Nat := table64% "c1120.dat"

theorem checked1120 : tested item1120 2104925626496 := by
  constructor <;> decide +kernel

noncomputable def item1121 : Nat → Nat := table64% "c1121.dat"

theorem checked1121 : tested item1121 1044497872016 := by
  constructor <;> decide +kernel

noncomputable def item1123 : Nat → Nat := table64% "c1123.dat"

theorem checked1123 : tested item1123 941225142032 := by
  constructor <;> decide +kernel

noncomputable def item1124 : Nat → Nat := table64% "c1124.dat"

theorem checked1124 : tested item1124 5172083885056 := by
  constructor <;> decide +kernel

#print axioms checked1124

end CollatzLocal.Frugal.Gain.Books.Archive
end
