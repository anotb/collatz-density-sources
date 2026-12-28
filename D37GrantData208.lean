module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1873 : Nat → Nat := table64% "c1873.dat"

theorem checked1873 : tested item1873 1662227101056 := by
  constructor <;> decide +kernel

noncomputable def item1874 : Nat → Nat := table64% "c1874.dat"

theorem checked1874 : tested item1874 1675247599840 := by
  constructor <;> decide +kernel

noncomputable def item1876 : Nat → Nat := table64% "c1876.dat"

theorem checked1876 : tested item1876 4183065188544 := by
  constructor <;> decide +kernel

noncomputable def item1877 : Nat → Nat := table64% "c1877.dat"

theorem checked1877 : tested item1877 1130506118912 := by
  constructor <;> decide +kernel

noncomputable def item1879 : Nat → Nat := table64% "c1879.dat"

theorem checked1879 : tested item1879 1013932745776 := by
  constructor <;> decide +kernel

noncomputable def item1880 : Nat → Nat := table64% "c1880.dat"

theorem checked1880 : tested item1880 5482503218432 := by
  constructor <;> decide +kernel

#print axioms checked1880

end CollatzLocal.Frugal.Gain.Books.Archive
end
