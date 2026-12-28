module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1909 : Nat → Nat := table64% "c1909.dat"

theorem checked1909 : tested item1909 939501694944 := by
  constructor <;> decide +kernel

noncomputable def item1910 : Nat → Nat := table64% "c1910.dat"

theorem checked1910 : tested item1910 3697227399680 := by
  constructor <;> decide +kernel

noncomputable def item1912 : Nat → Nat := table64% "c1912.dat"

theorem checked1912 : tested item1912 2011794837344 := by
  constructor <;> decide +kernel

noncomputable def item1913 : Nat → Nat := table64% "c1913.dat"

theorem checked1913 : tested item1913 826847033552 := by
  constructor <;> decide +kernel

noncomputable def item1915 : Nat → Nat := table64% "c1915.dat"

theorem checked1915 : tested item1915 888033497184 := by
  constructor <;> decide +kernel

noncomputable def item1916 : Nat → Nat := table64% "c1916.dat"

theorem checked1916 : tested item1916 1884582721760 := by
  constructor <;> decide +kernel

#print axioms checked1916

end CollatzLocal.Frugal.Gain.Books.Archive
end
