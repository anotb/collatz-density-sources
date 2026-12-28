module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1144 : Nat → Nat := table64% "c1144.dat"

theorem checked1144 : tested item1144 2014477623680 := by
  constructor <;> decide +kernel

noncomputable def item1145 : Nat → Nat := table64% "c1145.dat"

theorem checked1145 : tested item1145 3028468121920 := by
  constructor <;> decide +kernel

noncomputable def item1147 : Nat → Nat := table64% "c1147.dat"

theorem checked1147 : tested item1147 3805628168448 := by
  constructor <;> decide +kernel

noncomputable def item1148 : Nat → Nat := table64% "c1148.dat"

theorem checked1148 : tested item1148 887254990832 := by
  constructor <;> decide +kernel

noncomputable def item1150 : Nat → Nat := table64% "c1150.dat"

theorem checked1150 : tested item1150 869837324752 := by
  constructor <;> decide +kernel

noncomputable def item1151 : Nat → Nat := table64% "c1151.dat"

theorem checked1151 : tested item1151 2790490062720 := by
  constructor <;> decide +kernel

#print axioms checked1151

end CollatzLocal.Frugal.Gain.Books.Archive
end
