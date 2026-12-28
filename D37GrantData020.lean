module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item181 : Nat → Nat := table64% "c0181.dat"

theorem checked181 : tested item181 1094404889408 := by
  constructor <;> decide +kernel

noncomputable def item182 : Nat → Nat := table64% "c0182.dat"

theorem checked182 : tested item182 11222373633664 := by
  constructor <;> decide +kernel

noncomputable def item184 : Nat → Nat := table64% "c0184.dat"

theorem checked184 : tested item184 2275371667648 := by
  constructor <;> decide +kernel

noncomputable def item185 : Nat → Nat := table64% "c0185.dat"

theorem checked185 : tested item185 472176104432 := by
  constructor <;> decide +kernel

noncomputable def item187 : Nat → Nat := table64% "c0187.dat"

theorem checked187 : tested item187 1302955164128 := by
  constructor <;> decide +kernel

noncomputable def item188 : Nat → Nat := table64% "c0188.dat"

theorem checked188 : tested item188 3836118604608 := by
  constructor <;> decide +kernel

#print axioms checked188

end CollatzLocal.Frugal.Gain.Books.Archive
end
