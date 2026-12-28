module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item928 : Nat → Nat := table64% "c0928.dat"

theorem checked928 : tested item928 1298337474688 := by
  constructor <;> decide +kernel

noncomputable def item929 : Nat → Nat := table64% "c0929.dat"

theorem checked929 : tested item929 1234201841184 := by
  constructor <;> decide +kernel

noncomputable def item931 : Nat → Nat := table64% "c0931.dat"

theorem checked931 : tested item931 3321783547456 := by
  constructor <;> decide +kernel

noncomputable def item932 : Nat → Nat := table64% "c0932.dat"

theorem checked932 : tested item932 860378063408 := by
  constructor <;> decide +kernel

noncomputable def item934 : Nat → Nat := table64% "c0934.dat"

theorem checked934 : tested item934 1598567076160 := by
  constructor <;> decide +kernel

noncomputable def item935 : Nat → Nat := table64% "c0935.dat"

theorem checked935 : tested item935 5104804793856 := by
  constructor <;> decide +kernel

#print axioms checked935

end CollatzLocal.Frugal.Gain.Books.Archive
end
