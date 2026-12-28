module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item244 : Nat → Nat := table64% "c0244.dat"

theorem checked244 : tested item244 2135198157056 := by
  constructor <;> decide +kernel

noncomputable def item245 : Nat → Nat := table64% "c0245.dat"

theorem checked245 : tested item245 1727301426848 := by
  constructor <;> decide +kernel

noncomputable def item247 : Nat → Nat := table64% "c0247.dat"

theorem checked247 : tested item247 1633117539744 := by
  constructor <;> decide +kernel

noncomputable def item248 : Nat → Nat := table64% "c0248.dat"

theorem checked248 : tested item248 2808604277088 := by
  constructor <;> decide +kernel

noncomputable def item250 : Nat → Nat := table64% "c0250.dat"

theorem checked250 : tested item250 1226005395232 := by
  constructor <;> decide +kernel

noncomputable def item251 : Nat → Nat := table64% "c0251.dat"

theorem checked251 : tested item251 3300242351872 := by
  constructor <;> decide +kernel

#print axioms checked251

end CollatzLocal.Frugal.Gain.Books.Archive
end
