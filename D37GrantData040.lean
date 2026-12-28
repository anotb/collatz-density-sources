module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item361 : Nat → Nat := table64% "c0361.dat"

theorem checked361 : tested item361 2549875249216 := by
  constructor <;> decide +kernel

noncomputable def item362 : Nat → Nat := table64% "c0362.dat"

theorem checked362 : tested item362 1869655578816 := by
  constructor <;> decide +kernel

noncomputable def item364 : Nat → Nat := table64% "c0364.dat"

theorem checked364 : tested item364 8367561096576 := by
  constructor <;> decide +kernel

noncomputable def item365 : Nat → Nat := table64% "c0365.dat"

theorem checked365 : tested item365 902816627984 := by
  constructor <;> decide +kernel

noncomputable def item367 : Nat → Nat := table64% "c0367.dat"

theorem checked367 : tested item367 959976443760 := by
  constructor <;> decide +kernel

noncomputable def item368 : Nat → Nat := table64% "c0368.dat"

theorem checked368 : tested item368 3287141747584 := by
  constructor <;> decide +kernel

#print axioms checked368

end CollatzLocal.Frugal.Gain.Books.Archive
end
