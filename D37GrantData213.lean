module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1918 : Nat → Nat := table64% "c1918.dat"

theorem checked1918 : tested item1918 833931133184 := by
  constructor <;> decide +kernel

noncomputable def item1919 : Nat → Nat := table64% "c1919.dat"

theorem checked1919 : tested item1919 2814424538816 := by
  constructor <;> decide +kernel

noncomputable def item1921 : Nat → Nat := table64% "c1921.dat"

theorem checked1921 : tested item1921 1933075340672 := by
  constructor <;> decide +kernel

noncomputable def item1922 : Nat → Nat := table64% "c1922.dat"

theorem checked1922 : tested item1922 894013449072 := by
  constructor <;> decide +kernel

noncomputable def item1924 : Nat → Nat := table64% "c1924.dat"

theorem checked1924 : tested item1924 735246983296 := by
  constructor <;> decide +kernel

noncomputable def item1925 : Nat → Nat := table64% "c1925.dat"

theorem checked1925 : tested item1925 1809338047808 := by
  constructor <;> decide +kernel

#print axioms checked1925

end CollatzLocal.Frugal.Gain.Books.Archive
end
