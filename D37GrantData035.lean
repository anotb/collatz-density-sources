module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item316 : Nat → Nat := table64% "c0316.dat"

theorem checked316 : tested item316 818206855424 := by
  constructor <;> decide +kernel

noncomputable def item317 : Nat → Nat := table64% "c0317.dat"

theorem checked317 : tested item317 3506956506944 := by
  constructor <;> decide +kernel

noncomputable def item319 : Nat → Nat := table64% "c0319.dat"

theorem checked319 : tested item319 4775567108864 := by
  constructor <;> decide +kernel

noncomputable def item320 : Nat → Nat := table64% "c0320.dat"

theorem checked320 : tested item320 664615684224 := by
  constructor <;> decide +kernel

noncomputable def item322 : Nat → Nat := table64% "c0322.dat"

theorem checked322 : tested item322 835933954720 := by
  constructor <;> decide +kernel

noncomputable def item323 : Nat → Nat := table64% "c0323.dat"

theorem checked323 : tested item323 3920243444416 := by
  constructor <;> decide +kernel

#print axioms checked323

end CollatzLocal.Frugal.Gain.Books.Archive
end
