module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1180 : Nat → Nat := table64% "c1180.dat"

theorem checked1180 : tested item1180 764727032656 := by
  constructor <;> decide +kernel

noncomputable def item1181 : Nat → Nat := table64% "c1181.dat"

theorem checked1181 : tested item1181 2817267817408 := by
  constructor <;> decide +kernel

noncomputable def item1183 : Nat → Nat := table64% "c1183.dat"

theorem checked1183 : tested item1183 1178827220512 := by
  constructor <;> decide +kernel

noncomputable def item1184 : Nat → Nat := table64% "c1184.dat"

theorem checked1184 : tested item1184 896875607264 := by
  constructor <;> decide +kernel

noncomputable def item1186 : Nat → Nat := table64% "c1186.dat"

theorem checked1186 : tested item1186 820044586672 := by
  constructor <;> decide +kernel

noncomputable def item1187 : Nat → Nat := table64% "c1187.dat"

theorem checked1187 : tested item1187 2600525331392 := by
  constructor <;> decide +kernel

#print axioms checked1187

end CollatzLocal.Frugal.Gain.Books.Archive
end
