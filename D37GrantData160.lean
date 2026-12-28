module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1441 : Nat → Nat := table64% "c1441.dat"

theorem checked1441 : tested item1441 2293127740160 := by
  constructor <;> decide +kernel

noncomputable def item1442 : Nat → Nat := table64% "c1442.dat"

theorem checked1442 : tested item1442 1134062055136 := by
  constructor <;> decide +kernel

noncomputable def item1444 : Nat → Nat := table64% "c1444.dat"

theorem checked1444 : tested item1444 4066593967040 := by
  constructor <;> decide +kernel

noncomputable def item1445 : Nat → Nat := table64% "c1445.dat"

theorem checked1445 : tested item1445 796246805872 := by
  constructor <;> decide +kernel

noncomputable def item1447 : Nat → Nat := table64% "c1447.dat"

theorem checked1447 : tested item1447 774615397552 := by
  constructor <;> decide +kernel

noncomputable def item1448 : Nat → Nat := table64% "c1448.dat"

theorem checked1448 : tested item1448 5520501410944 := by
  constructor <;> decide +kernel

#print axioms checked1448

end CollatzLocal.Frugal.Gain.Books.Archive
end
