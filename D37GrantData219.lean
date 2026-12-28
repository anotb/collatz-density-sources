module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1972 : Nat → Nat := table64% "c1972.dat"

theorem checked1972 : tested item1972 2103514541664 := by
  constructor <;> decide +kernel

noncomputable def item1973 : Nat → Nat := table64% "c1973.dat"

theorem checked1973 : tested item1973 1571683811712 := by
  constructor <;> decide +kernel

noncomputable def item1975 : Nat → Nat := table64% "c1975.dat"

theorem checked1975 : tested item1975 1325144199552 := by
  constructor <;> decide +kernel

noncomputable def item1976 : Nat → Nat := table64% "c1976.dat"

theorem checked1976 : tested item1976 658911489984 := by
  constructor <;> decide +kernel

noncomputable def item1978 : Nat → Nat := table64% "c1978.dat"

theorem checked1978 : tested item1978 1076976540896 := by
  constructor <;> decide +kernel

noncomputable def item1979 : Nat → Nat := table64% "c1979.dat"

theorem checked1979 : tested item1979 719643157760 := by
  constructor <;> decide +kernel

#print axioms checked1979

end CollatzLocal.Frugal.Gain.Books.Archive
end
