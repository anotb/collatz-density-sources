module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2080 : Nat → Nat := table64% "c2080.dat"

theorem checked2080 : tested item2080 1490680621024 := by
  constructor <;> decide +kernel

noncomputable def item2081 : Nat → Nat := table64% "c2081.dat"

theorem checked2081 : tested item2081 3976006416064 := by
  constructor <;> decide +kernel

noncomputable def item2083 : Nat → Nat := table64% "c2083.dat"

theorem checked2083 : tested item2083 1484559190784 := by
  constructor <;> decide +kernel

noncomputable def item2084 : Nat → Nat := table64% "c2084.dat"

theorem checked2084 : tested item2084 789946543392 := by
  constructor <;> decide +kernel

noncomputable def item2086 : Nat → Nat := table64% "c2086.dat"

theorem checked2086 : tested item2086 856377040224 := by
  constructor <;> decide +kernel

noncomputable def item2087 : Nat → Nat := table64% "c2087.dat"

theorem checked2087 : tested item2087 1317282491296 := by
  constructor <;> decide +kernel

#print axioms checked2087

end CollatzLocal.Frugal.Gain.Books.Archive
end
