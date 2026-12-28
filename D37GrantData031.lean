module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item280 : Nat → Nat := table64% "c0280.dat"

theorem checked280 : tested item280 1226829124896 := by
  constructor <;> decide +kernel

noncomputable def item281 : Nat → Nat := table64% "c0281.dat"

theorem checked281 : tested item281 1818735200224 := by
  constructor <;> decide +kernel

noncomputable def item283 : Nat → Nat := table64% "c0283.dat"

theorem checked283 : tested item283 4226930485952 := by
  constructor <;> decide +kernel

noncomputable def item284 : Nat → Nat := table64% "c0284.dat"

theorem checked284 : tested item284 829570000528 := by
  constructor <;> decide +kernel

noncomputable def item286 : Nat → Nat := table64% "c0286.dat"

theorem checked286 : tested item286 1317978870784 := by
  constructor <;> decide +kernel

noncomputable def item287 : Nat → Nat := table64% "c0287.dat"

theorem checked287 : tested item287 1940870480288 := by
  constructor <;> decide +kernel

#print axioms checked287

end CollatzLocal.Frugal.Gain.Books.Archive
end
