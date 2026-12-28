module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item253 : Nat → Nat := table64% "c0253.dat"

theorem checked253 : tested item253 3608291672064 := by
  constructor <;> decide +kernel

noncomputable def item254 : Nat → Nat := table64% "c0254.dat"

theorem checked254 : tested item254 1350737879776 := by
  constructor <;> decide +kernel

noncomputable def item256 : Nat → Nat := table64% "c0256.dat"

theorem checked256 : tested item256 2234713116480 := by
  constructor <;> decide +kernel

noncomputable def item257 : Nat → Nat := table64% "c0257.dat"

theorem checked257 : tested item257 1028744246224 := by
  constructor <;> decide +kernel

noncomputable def item259 : Nat → Nat := table64% "c0259.dat"

theorem checked259 : tested item259 819686878624 := by
  constructor <;> decide +kernel

noncomputable def item260 : Nat → Nat := table64% "c0260.dat"

theorem checked260 : tested item260 2130412130048 := by
  constructor <;> decide +kernel

#print axioms checked260

end CollatzLocal.Frugal.Gain.Books.Archive
end
