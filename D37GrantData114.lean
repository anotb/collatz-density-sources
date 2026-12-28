module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1027 : Nat → Nat := table64% "c1027.dat"

theorem checked1027 : tested item1027 1019780921312 := by
  constructor <;> decide +kernel

noncomputable def item1028 : Nat → Nat := table64% "c1028.dat"

theorem checked1028 : tested item1028 3331292606848 := by
  constructor <;> decide +kernel

noncomputable def item1030 : Nat → Nat := table64% "c1030.dat"

theorem checked1030 : tested item1030 1299716944128 := by
  constructor <;> decide +kernel

noncomputable def item1031 : Nat → Nat := table64% "c1031.dat"

theorem checked1031 : tested item1031 2034465825728 := by
  constructor <;> decide +kernel

noncomputable def item1033 : Nat → Nat := table64% "c1033.dat"

theorem checked1033 : tested item1033 965181069408 := by
  constructor <;> decide +kernel

noncomputable def item1034 : Nat → Nat := table64% "c1034.dat"

theorem checked1034 : tested item1034 1215771664928 := by
  constructor <;> decide +kernel

#print axioms checked1034

end CollatzLocal.Frugal.Gain.Books.Archive
end
