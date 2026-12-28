module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1189 : Nat → Nat := table64% "c1189.dat"

theorem checked1189 : tested item1189 853487157376 := by
  constructor <;> decide +kernel

noncomputable def item1190 : Nat → Nat := table64% "c1190.dat"

theorem checked1190 : tested item1190 2097749252992 := by
  constructor <;> decide +kernel

noncomputable def item1192 : Nat → Nat := table64% "c1192.dat"

theorem checked1192 : tested item1192 3798711601664 := by
  constructor <;> decide +kernel

noncomputable def item1193 : Nat → Nat := table64% "c1193.dat"

theorem checked1193 : tested item1193 714860225408 := by
  constructor <;> decide +kernel

noncomputable def item1195 : Nat → Nat := table64% "c1195.dat"

theorem checked1195 : tested item1195 1217165340768 := by
  constructor <;> decide +kernel

noncomputable def item1196 : Nat → Nat := table64% "c1196.dat"

theorem checked1196 : tested item1196 1985682303584 := by
  constructor <;> decide +kernel

#print axioms checked1196

end CollatzLocal.Frugal.Gain.Books.Archive
end
