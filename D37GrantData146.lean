module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1315 : Nat → Nat := table64% "c1315.dat"

theorem checked1315 : tested item1315 875908525488 := by
  constructor <;> decide +kernel

noncomputable def item1316 : Nat → Nat := table64% "c1316.dat"

theorem checked1316 : tested item1316 6390996075904 := by
  constructor <;> decide +kernel

noncomputable def item1318 : Nat → Nat := table64% "c1318.dat"

theorem checked1318 : tested item1318 2695114053056 := by
  constructor <;> decide +kernel

noncomputable def item1319 : Nat → Nat := table64% "c1319.dat"

theorem checked1319 : tested item1319 462025477632 := by
  constructor <;> decide +kernel

noncomputable def item1321 : Nat → Nat := table64% "c1321.dat"

theorem checked1321 : tested item1321 2719702595328 := by
  constructor <;> decide +kernel

noncomputable def item1322 : Nat → Nat := table64% "c1322.dat"

theorem checked1322 : tested item1322 8469834895744 := by
  constructor <;> decide +kernel

#print axioms checked1322

end CollatzLocal.Frugal.Gain.Books.Archive
end
