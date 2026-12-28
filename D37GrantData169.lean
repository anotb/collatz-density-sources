module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1522 : Nat → Nat := table64% "c1522.dat"

theorem checked1522 : tested item1522 1208725645888 := by
  constructor <;> decide +kernel

noncomputable def item1523 : Nat → Nat := table64% "c1523.dat"

theorem checked1523 : tested item1523 1682303436448 := by
  constructor <;> decide +kernel

noncomputable def item1525 : Nat → Nat := table64% "c1525.dat"

theorem checked1525 : tested item1525 2469901087424 := by
  constructor <;> decide +kernel

noncomputable def item1526 : Nat → Nat := table64% "c1526.dat"

theorem checked1526 : tested item1526 912815912464 := by
  constructor <;> decide +kernel

noncomputable def item1528 : Nat → Nat := table64% "c1528.dat"

theorem checked1528 : tested item1528 1337693090944 := by
  constructor <;> decide +kernel

noncomputable def item1529 : Nat → Nat := table64% "c1529.dat"

theorem checked1529 : tested item1529 3426000225344 := by
  constructor <;> decide +kernel

#print axioms checked1529

end CollatzLocal.Frugal.Gain.Books.Archive
end
