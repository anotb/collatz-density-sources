module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1081 : Nat → Nat := table64% "c1081.dat"

theorem checked1081 : tested item1081 2123422362208 := by
  constructor <;> decide +kernel

noncomputable def item1082 : Nat → Nat := table64% "c1082.dat"

theorem checked1082 : tested item1082 1357924040736 := by
  constructor <;> decide +kernel

noncomputable def item1084 : Nat → Nat := table64% "c1084.dat"

theorem checked1084 : tested item1084 1685267289248 := by
  constructor <;> decide +kernel

noncomputable def item1085 : Nat → Nat := table64% "c1085.dat"

theorem checked1085 : tested item1085 1715698609888 := by
  constructor <;> decide +kernel

noncomputable def item1087 : Nat → Nat := table64% "c1087.dat"

theorem checked1087 : tested item1087 1180263153984 := by
  constructor <;> decide +kernel

noncomputable def item1088 : Nat → Nat := table64% "c1088.dat"

theorem checked1088 : tested item1088 848653996064 := by
  constructor <;> decide +kernel

#print axioms checked1088

end CollatzLocal.Frugal.Gain.Books.Archive
end
