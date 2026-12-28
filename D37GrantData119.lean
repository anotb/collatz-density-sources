module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1072 : Nat → Nat := table64% "c1072.dat"

theorem checked1072 : tested item1072 790193730576 := by
  constructor <;> decide +kernel

noncomputable def item1073 : Nat → Nat := table64% "c1073.dat"

theorem checked1073 : tested item1073 4550590056192 := by
  constructor <;> decide +kernel

noncomputable def item1075 : Nat → Nat := table64% "c1075.dat"

theorem checked1075 : tested item1075 2576746458816 := by
  constructor <;> decide +kernel

noncomputable def item1076 : Nat → Nat := table64% "c1076.dat"

theorem checked1076 : tested item1076 668857792160 := by
  constructor <;> decide +kernel

noncomputable def item1078 : Nat → Nat := table64% "c1078.dat"

theorem checked1078 : tested item1078 2214067344544 := by
  constructor <;> decide +kernel

noncomputable def item1079 : Nat → Nat := table64% "c1079.dat"

theorem checked1079 : tested item1079 10745809365888 := by
  constructor <;> decide +kernel

#print axioms checked1079

end CollatzLocal.Frugal.Gain.Books.Archive
end
