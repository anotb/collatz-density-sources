module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1855 : Nat → Nat := table64% "c1855.dat"

theorem checked1855 : tested item1855 1066263251920 := by
  constructor <;> decide +kernel

noncomputable def item1856 : Nat → Nat := table64% "c1856.dat"

theorem checked1856 : tested item1856 2092959489792 := by
  constructor <;> decide +kernel

noncomputable def item1858 : Nat → Nat := table64% "c1858.dat"

theorem checked1858 : tested item1858 2582390949632 := by
  constructor <;> decide +kernel

noncomputable def item1859 : Nat → Nat := table64% "c1859.dat"

theorem checked1859 : tested item1859 432451066816 := by
  constructor <;> decide +kernel

noncomputable def item1861 : Nat → Nat := table64% "c1861.dat"

theorem checked1861 : tested item1861 1418754391680 := by
  constructor <;> decide +kernel

noncomputable def item1862 : Nat → Nat := table64% "c1862.dat"

theorem checked1862 : tested item1862 5044131950528 := by
  constructor <;> decide +kernel

#print axioms checked1862

end CollatzLocal.Frugal.Gain.Books.Archive
end
