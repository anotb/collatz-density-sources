module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1666 : Nat → Nat := table64% "c1666.dat"

theorem checked1666 : tested item1666 1746632061024 := by
  constructor <;> decide +kernel

noncomputable def item1667 : Nat → Nat := table64% "c1667.dat"

theorem checked1667 : tested item1667 2236736453824 := by
  constructor <;> decide +kernel

noncomputable def item1669 : Nat → Nat := table64% "c1669.dat"

theorem checked1669 : tested item1669 1739817064544 := by
  constructor <;> decide +kernel

noncomputable def item1670 : Nat → Nat := table64% "c1670.dat"

theorem checked1670 : tested item1670 583633942272 := by
  constructor <;> decide +kernel

noncomputable def item1672 : Nat → Nat := table64% "c1672.dat"

theorem checked1672 : tested item1672 749024381184 := by
  constructor <;> decide +kernel

noncomputable def item1673 : Nat → Nat := table64% "c1673.dat"

theorem checked1673 : tested item1673 2429166455648 := by
  constructor <;> decide +kernel

#print axioms checked1673

end CollatzLocal.Frugal.Gain.Books.Archive
end
