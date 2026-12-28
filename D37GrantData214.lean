module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1927 : Nat → Nat := table64% "c1927.dat"

theorem checked1927 : tested item1927 1303052751168 := by
  constructor <;> decide +kernel

noncomputable def item1928 : Nat → Nat := table64% "c1928.dat"

theorem checked1928 : tested item1928 1276527984384 := by
  constructor <;> decide +kernel

noncomputable def item1930 : Nat → Nat := table64% "c1930.dat"

theorem checked1930 : tested item1930 2309440638656 := by
  constructor <;> decide +kernel

noncomputable def item1931 : Nat → Nat := table64% "c1931.dat"

theorem checked1931 : tested item1931 657708924144 := by
  constructor <;> decide +kernel

noncomputable def item1933 : Nat → Nat := table64% "c1933.dat"

theorem checked1933 : tested item1933 1213256856768 := by
  constructor <;> decide +kernel

noncomputable def item1934 : Nat → Nat := table64% "c1934.dat"

theorem checked1934 : tested item1934 3067438320128 := by
  constructor <;> decide +kernel

#print axioms checked1934

end CollatzLocal.Frugal.Gain.Books.Archive
end
