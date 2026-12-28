module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2107 : Nat → Nat := table64% "c2107.dat"

theorem checked2107 : tested item2107 1565254267360 := by
  constructor <;> decide +kernel

noncomputable def item2108 : Nat → Nat := table64% "c2108.dat"

theorem checked2108 : tested item2108 2786669456512 := by
  constructor <;> decide +kernel

noncomputable def item2110 : Nat → Nat := table64% "c2110.dat"

theorem checked2110 : tested item2110 2139530203136 := by
  constructor <;> decide +kernel

noncomputable def item2111 : Nat → Nat := table64% "c2111.dat"

theorem checked2111 : tested item2111 1624314765920 := by
  constructor <;> decide +kernel

noncomputable def item2113 : Nat → Nat := table64% "c2113.dat"

theorem checked2113 : tested item2113 1221651108512 := by
  constructor <;> decide +kernel

noncomputable def item2114 : Nat → Nat := table64% "c2114.dat"

theorem checked2114 : tested item2114 1388640475104 := by
  constructor <;> decide +kernel

#print axioms checked2114

end CollatzLocal.Frugal.Gain.Books.Archive
end
