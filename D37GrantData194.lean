module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1747 : Nat → Nat := table64% "c1747.dat"

theorem checked1747 : tested item1747 832160222784 := by
  constructor <;> decide +kernel

noncomputable def item1748 : Nat → Nat := table64% "c1748.dat"

theorem checked1748 : tested item1748 2554760090112 := by
  constructor <;> decide +kernel

noncomputable def item1750 : Nat → Nat := table64% "c1750.dat"

theorem checked1750 : tested item1750 1236518273440 := by
  constructor <;> decide +kernel

noncomputable def item1751 : Nat → Nat := table64% "c1751.dat"

theorem checked1751 : tested item1751 1078840236592 := by
  constructor <;> decide +kernel

noncomputable def item1753 : Nat → Nat := table64% "c1753.dat"

theorem checked1753 : tested item1753 738357289568 := by
  constructor <;> decide +kernel

noncomputable def item1754 : Nat → Nat := table64% "c1754.dat"

theorem checked1754 : tested item1754 1819635230688 := by
  constructor <;> decide +kernel

#print axioms checked1754

end CollatzLocal.Frugal.Gain.Books.Archive
end
