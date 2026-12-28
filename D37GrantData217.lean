module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1954 : Nat → Nat := table64% "c1954.dat"

theorem checked1954 : tested item1954 3293109162752 := by
  constructor <;> decide +kernel

noncomputable def item1955 : Nat → Nat := table64% "c1955.dat"

theorem checked1955 : tested item1955 1076596943168 := by
  constructor <;> decide +kernel

noncomputable def item1957 : Nat → Nat := table64% "c1957.dat"

theorem checked1957 : tested item1957 3467962955520 := by
  constructor <;> decide +kernel

noncomputable def item1958 : Nat → Nat := table64% "c1958.dat"

theorem checked1958 : tested item1958 1017132151856 := by
  constructor <;> decide +kernel

noncomputable def item1960 : Nat → Nat := table64% "c1960.dat"

theorem checked1960 : tested item1960 870518141536 := by
  constructor <;> decide +kernel

noncomputable def item1961 : Nat → Nat := table64% "c1961.dat"

theorem checked1961 : tested item1961 2115413697280 := by
  constructor <;> decide +kernel

#print axioms checked1961

end CollatzLocal.Frugal.Gain.Books.Archive
end
