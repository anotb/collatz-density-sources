module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1468 : Nat → Nat := table64% "c1468.dat"

theorem checked1468 : tested item1468 2332926748352 := by
  constructor <;> decide +kernel

noncomputable def item1469 : Nat → Nat := table64% "c1469.dat"

theorem checked1469 : tested item1469 1580673583232 := by
  constructor <;> decide +kernel

noncomputable def item1471 : Nat → Nat := table64% "c1471.dat"

theorem checked1471 : tested item1471 2099659657792 := by
  constructor <;> decide +kernel

noncomputable def item1472 : Nat → Nat := table64% "c1472.dat"

theorem checked1472 : tested item1472 672788088576 := by
  constructor <;> decide +kernel

noncomputable def item1474 : Nat → Nat := table64% "c1474.dat"

theorem checked1474 : tested item1474 722417965552 := by
  constructor <;> decide +kernel

noncomputable def item1475 : Nat → Nat := table64% "c1475.dat"

theorem checked1475 : tested item1475 2400894720608 := by
  constructor <;> decide +kernel

#print axioms checked1475

end CollatzLocal.Frugal.Gain.Books.Archive
end
