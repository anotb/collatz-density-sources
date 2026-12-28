module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item334 : Nat → Nat := table64% "c0334.dat"

theorem checked334 : tested item334 5776666678720 := by
  constructor <;> decide +kernel

noncomputable def item335 : Nat → Nat := table64% "c0335.dat"

theorem checked335 : tested item335 1376723724192 := by
  constructor <;> decide +kernel

noncomputable def item337 : Nat → Nat := table64% "c0337.dat"

theorem checked337 : tested item337 4101928166080 := by
  constructor <;> decide +kernel

noncomputable def item338 : Nat → Nat := table64% "c0338.dat"

theorem checked338 : tested item338 967399409424 := by
  constructor <;> decide +kernel

noncomputable def item340 : Nat → Nat := table64% "c0340.dat"

theorem checked340 : tested item340 721842140032 := by
  constructor <;> decide +kernel

noncomputable def item341 : Nat → Nat := table64% "c0341.dat"

theorem checked341 : tested item341 2680875421056 := by
  constructor <;> decide +kernel

#print axioms checked341

end CollatzLocal.Frugal.Gain.Books.Archive
end
