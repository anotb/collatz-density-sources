module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1387 : Nat → Nat := table64% "c1387.dat"

theorem checked1387 : tested item1387 1790384124416 := by
  constructor <;> decide +kernel

noncomputable def item1388 : Nat → Nat := table64% "c1388.dat"

theorem checked1388 : tested item1388 1146142191968 := by
  constructor <;> decide +kernel

noncomputable def item1390 : Nat → Nat := table64% "c1390.dat"

theorem checked1390 : tested item1390 6552519611136 := by
  constructor <;> decide +kernel

noncomputable def item1391 : Nat → Nat := table64% "c1391.dat"

theorem checked1391 : tested item1391 663784416784 := by
  constructor <;> decide +kernel

noncomputable def item1393 : Nat → Nat := table64% "c1393.dat"

theorem checked1393 : tested item1393 688395802352 := by
  constructor <;> decide +kernel

noncomputable def item1394 : Nat → Nat := table64% "c1394.dat"

theorem checked1394 : tested item1394 2087326955584 := by
  constructor <;> decide +kernel

#print axioms checked1394

end CollatzLocal.Frugal.Gain.Books.Archive
end
