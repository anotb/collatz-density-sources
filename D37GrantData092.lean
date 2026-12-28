module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item829 : Nat → Nat := table64% "c0829.dat"

theorem checked829 : tested item829 764985634336 := by
  constructor <;> decide +kernel

noncomputable def item830 : Nat → Nat := table64% "c0830.dat"

theorem checked830 : tested item830 4173405741888 := by
  constructor <;> decide +kernel

noncomputable def item832 : Nat → Nat := table64% "c0832.dat"

theorem checked832 : tested item832 3713746747520 := by
  constructor <;> decide +kernel

noncomputable def item833 : Nat → Nat := table64% "c0833.dat"

theorem checked833 : tested item833 970168402352 := by
  constructor <;> decide +kernel

noncomputable def item835 : Nat → Nat := table64% "c0835.dat"

theorem checked835 : tested item835 1983190162848 := by
  constructor <;> decide +kernel

noncomputable def item836 : Nat → Nat := table64% "c0836.dat"

theorem checked836 : tested item836 5230982212224 := by
  constructor <;> decide +kernel

#print axioms checked836

end CollatzLocal.Frugal.Gain.Books.Archive
end
