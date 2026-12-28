module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1756 : Nat → Nat := table64% "c1756.dat"

theorem checked1756 : tested item1756 1265308447200 := by
  constructor <;> decide +kernel

noncomputable def item1757 : Nat → Nat := table64% "c1757.dat"

theorem checked1757 : tested item1757 3729528998080 := by
  constructor <;> decide +kernel

noncomputable def item1759 : Nat → Nat := table64% "c1759.dat"

theorem checked1759 : tested item1759 1423199779008 := by
  constructor <;> decide +kernel

noncomputable def item1760 : Nat → Nat := table64% "c1760.dat"

theorem checked1760 : tested item1760 2777434864160 := by
  constructor <;> decide +kernel

noncomputable def item1762 : Nat → Nat := table64% "c1762.dat"

theorem checked1762 : tested item1762 1323905390592 := by
  constructor <;> decide +kernel

noncomputable def item1763 : Nat → Nat := table64% "c1763.dat"

theorem checked1763 : tested item1763 907992784752 := by
  constructor <;> decide +kernel

#print axioms checked1763

end CollatzLocal.Frugal.Gain.Books.Archive
end
