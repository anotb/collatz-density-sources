module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1801 : Nat → Nat := table64% "c1801.dat"

theorem checked1801 : tested item1801 716520363552 := by
  constructor <;> decide +kernel

noncomputable def item1802 : Nat → Nat := table64% "c1802.dat"

theorem checked1802 : tested item1802 3430972268544 := by
  constructor <;> decide +kernel

noncomputable def item1804 : Nat → Nat := table64% "c1804.dat"

theorem checked1804 : tested item1804 2313289834944 := by
  constructor <;> decide +kernel

noncomputable def item1805 : Nat → Nat := table64% "c1805.dat"

theorem checked1805 : tested item1805 552052598800 := by
  constructor <;> decide +kernel

noncomputable def item1807 : Nat → Nat := table64% "c1807.dat"

theorem checked1807 : tested item1807 3149103444480 := by
  constructor <;> decide +kernel

noncomputable def item1808 : Nat → Nat := table64% "c1808.dat"

theorem checked1808 : tested item1808 4967483667584 := by
  constructor <;> decide +kernel

#print axioms checked1808

end CollatzLocal.Frugal.Gain.Books.Archive
end
