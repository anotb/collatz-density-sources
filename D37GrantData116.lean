module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1045 : Nat → Nat := table64% "c1045.dat"

theorem checked1045 : tested item1045 759025246416 := by
  constructor <;> decide +kernel

noncomputable def item1046 : Nat → Nat := table64% "c1046.dat"

theorem checked1046 : tested item1046 1973538152192 := by
  constructor <;> decide +kernel

noncomputable def item1048 : Nat → Nat := table64% "c1048.dat"

theorem checked1048 : tested item1048 6105461313600 := by
  constructor <;> decide +kernel

noncomputable def item1049 : Nat → Nat := table64% "c1049.dat"

theorem checked1049 : tested item1049 586446522928 := by
  constructor <;> decide +kernel

noncomputable def item1051 : Nat → Nat := table64% "c1051.dat"

theorem checked1051 : tested item1051 716434929824 := by
  constructor <;> decide +kernel

noncomputable def item1052 : Nat → Nat := table64% "c1052.dat"

theorem checked1052 : tested item1052 3026495541120 := by
  constructor <;> decide +kernel

#print axioms checked1052

end CollatzLocal.Frugal.Gain.Books.Archive
end
