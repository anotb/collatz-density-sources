module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item307 : Nat → Nat := table64% "c0307.dat"

theorem checked307 : tested item307 1759111711328 := by
  constructor <;> decide +kernel

noncomputable def item308 : Nat → Nat := table64% "c0308.dat"

theorem checked308 : tested item308 3144158350464 := by
  constructor <;> decide +kernel

noncomputable def item310 : Nat → Nat := table64% "c0310.dat"

theorem checked310 : tested item310 1965729582912 := by
  constructor <;> decide +kernel

noncomputable def item311 : Nat → Nat := table64% "c0311.dat"

theorem checked311 : tested item311 799779606736 := by
  constructor <;> decide +kernel

noncomputable def item313 : Nat → Nat := table64% "c0313.dat"

theorem checked313 : tested item313 1177116211264 := by
  constructor <;> decide +kernel

noncomputable def item314 : Nat → Nat := table64% "c0314.dat"

theorem checked314 : tested item314 3586346368512 := by
  constructor <;> decide +kernel

#print axioms checked314

end CollatzLocal.Frugal.Gain.Books.Archive
end
