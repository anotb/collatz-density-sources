module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1099 : Nat → Nat := table64% "c1099.dat"

theorem checked1099 : tested item1099 823015174736 := by
  constructor <;> decide +kernel

noncomputable def item1100 : Nat → Nat := table64% "c1100.dat"

theorem checked1100 : tested item1100 2584788813888 := by
  constructor <;> decide +kernel

noncomputable def item1102 : Nat → Nat := table64% "c1102.dat"

theorem checked1102 : tested item1102 1281901152384 := by
  constructor <;> decide +kernel

noncomputable def item1103 : Nat → Nat := table64% "c1103.dat"

theorem checked1103 : tested item1103 611659728304 := by
  constructor <;> decide +kernel

noncomputable def item1105 : Nat → Nat := table64% "c1105.dat"

theorem checked1105 : tested item1105 838542470688 := by
  constructor <;> decide +kernel

noncomputable def item1106 : Nat → Nat := table64% "c1106.dat"

theorem checked1106 : tested item1106 3461953883264 := by
  constructor <;> decide +kernel

#print axioms checked1106

end CollatzLocal.Frugal.Gain.Books.Archive
end
