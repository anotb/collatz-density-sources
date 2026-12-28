module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1108 : Nat → Nat := table64% "c1108.dat"

theorem checked1108 : tested item1108 1212756154016 := by
  constructor <;> decide +kernel

noncomputable def item1109 : Nat → Nat := table64% "c1109.dat"

theorem checked1109 : tested item1109 3224906827904 := by
  constructor <;> decide +kernel

noncomputable def item1111 : Nat → Nat := table64% "c1111.dat"

theorem checked1111 : tested item1111 1343997838976 := by
  constructor <;> decide +kernel

noncomputable def item1112 : Nat → Nat := table64% "c1112.dat"

theorem checked1112 : tested item1112 790259072624 := by
  constructor <;> decide +kernel

noncomputable def item1114 : Nat → Nat := table64% "c1114.dat"

theorem checked1114 : tested item1114 778453355200 := by
  constructor <;> decide +kernel

noncomputable def item1115 : Nat → Nat := table64% "c1115.dat"

theorem checked1115 : tested item1115 1163270986720 := by
  constructor <;> decide +kernel

#print axioms checked1115

end CollatzLocal.Frugal.Gain.Books.Archive
end
