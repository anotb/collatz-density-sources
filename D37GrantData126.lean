module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1135 : Nat → Nat := table64% "c1135.dat"

theorem checked1135 : tested item1135 1537774235488 := by
  constructor <;> decide +kernel

noncomputable def item1136 : Nat → Nat := table64% "c1136.dat"

theorem checked1136 : tested item1136 1996824766656 := by
  constructor <;> decide +kernel

noncomputable def item1138 : Nat → Nat := table64% "c1138.dat"

theorem checked1138 : tested item1138 1365287356448 := by
  constructor <;> decide +kernel

noncomputable def item1139 : Nat → Nat := table64% "c1139.dat"

theorem checked1139 : tested item1139 3144660634560 := by
  constructor <;> decide +kernel

noncomputable def item1141 : Nat → Nat := table64% "c1141.dat"

theorem checked1141 : tested item1141 991270404608 := by
  constructor <;> decide +kernel

noncomputable def item1142 : Nat → Nat := table64% "c1142.dat"

theorem checked1142 : tested item1142 966820658848 := by
  constructor <;> decide +kernel

#print axioms checked1142

end CollatzLocal.Frugal.Gain.Books.Archive
end
