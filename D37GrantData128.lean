module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1153 : Nat → Nat := table64% "c1153.dat"

theorem checked1153 : tested item1153 844630351728 := by
  constructor <;> decide +kernel

noncomputable def item1154 : Nat → Nat := table64% "c1154.dat"

theorem checked1154 : tested item1154 6676341033344 := by
  constructor <;> decide +kernel

noncomputable def item1156 : Nat → Nat := table64% "c1156.dat"

theorem checked1156 : tested item1156 2232704238848 := by
  constructor <;> decide +kernel

noncomputable def item1157 : Nat → Nat := table64% "c1157.dat"

theorem checked1157 : tested item1157 445176067720 := by
  constructor <;> decide +kernel

noncomputable def item1159 : Nat → Nat := table64% "c1159.dat"

theorem checked1159 : tested item1159 2273044822272 := by
  constructor <;> decide +kernel

noncomputable def item1160 : Nat → Nat := table64% "c1160.dat"

theorem checked1160 : tested item1160 4005385869568 := by
  constructor <;> decide +kernel

#print axioms checked1160

end CollatzLocal.Frugal.Gain.Books.Archive
end
