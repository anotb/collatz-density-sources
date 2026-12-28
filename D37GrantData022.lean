module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item199 : Nat → Nat := table64% "c0199.dat"

theorem checked199 : tested item199 1528192101632 := by
  constructor <;> decide +kernel

noncomputable def item200 : Nat → Nat := table64% "c0200.dat"

theorem checked200 : tested item200 1586663270880 := by
  constructor <;> decide +kernel

noncomputable def item202 : Nat → Nat := table64% "c0202.dat"

theorem checked202 : tested item202 3831808230336 := by
  constructor <;> decide +kernel

noncomputable def item203 : Nat → Nat := table64% "c0203.dat"

theorem checked203 : tested item203 661926792416 := by
  constructor <;> decide +kernel

noncomputable def item205 : Nat → Nat := table64% "c0205.dat"

theorem checked205 : tested item205 2901965618848 := by
  constructor <;> decide +kernel

noncomputable def item206 : Nat → Nat := table64% "c0206.dat"

theorem checked206 : tested item206 9880073433984 := by
  constructor <;> decide +kernel

#print axioms checked206

end CollatzLocal.Frugal.Gain.Books.Archive
end
