module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1369 : Nat → Nat := table64% "c1369.dat"

theorem checked1369 : tested item1369 814264589728 := by
  constructor <;> decide +kernel

noncomputable def item1370 : Nat → Nat := table64% "c1370.dat"

theorem checked1370 : tested item1370 3644307146944 := by
  constructor <;> decide +kernel

noncomputable def item1372 : Nat → Nat := table64% "c1372.dat"

theorem checked1372 : tested item1372 2482504819456 := by
  constructor <;> decide +kernel

noncomputable def item1373 : Nat → Nat := table64% "c1373.dat"

theorem checked1373 : tested item1373 665266943104 := by
  constructor <;> decide +kernel

noncomputable def item1375 : Nat → Nat := table64% "c1375.dat"

theorem checked1375 : tested item1375 988794545632 := by
  constructor <;> decide +kernel

noncomputable def item1376 : Nat → Nat := table64% "c1376.dat"

theorem checked1376 : tested item1376 7549680688512 := by
  constructor <;> decide +kernel

#print axioms checked1376

end CollatzLocal.Frugal.Gain.Books.Archive
end
