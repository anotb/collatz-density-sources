module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1819 : Nat → Nat := table64% "c1819.dat"

theorem checked1819 : tested item1819 1739679775936 := by
  constructor <;> decide +kernel

noncomputable def item1820 : Nat → Nat := table64% "c1820.dat"

theorem checked1820 : tested item1820 3161160977280 := by
  constructor <;> decide +kernel

noncomputable def item1822 : Nat → Nat := table64% "c1822.dat"

theorem checked1822 : tested item1822 11119655482112 := by
  constructor <;> decide +kernel

noncomputable def item1823 : Nat → Nat := table64% "c1823.dat"

theorem checked1823 : tested item1823 765597713664 := by
  constructor <;> decide +kernel

noncomputable def item1825 : Nat → Nat := table64% "c1825.dat"

theorem checked1825 : tested item1825 806564226384 := by
  constructor <;> decide +kernel

noncomputable def item1826 : Nat → Nat := table64% "c1826.dat"

theorem checked1826 : tested item1826 4008122766080 := by
  constructor <;> decide +kernel

#print axioms checked1826

end CollatzLocal.Frugal.Gain.Books.Archive
end
