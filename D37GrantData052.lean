module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item469 : Nat → Nat := table64% "c0469.dat"

theorem checked469 : tested item469 1610713208384 := by
  constructor <;> decide +kernel

noncomputable def item470 : Nat → Nat := table64% "c0470.dat"

theorem checked470 : tested item470 2050497905696 := by
  constructor <;> decide +kernel

noncomputable def item472 : Nat → Nat := table64% "c0472.dat"

theorem checked472 : tested item472 2078329762752 := by
  constructor <;> decide +kernel

noncomputable def item473 : Nat → Nat := table64% "c0473.dat"

theorem checked473 : tested item473 555628659568 := by
  constructor <;> decide +kernel

noncomputable def item475 : Nat → Nat := table64% "c0475.dat"

theorem checked475 : tested item475 1055933055744 := by
  constructor <;> decide +kernel

noncomputable def item476 : Nat → Nat := table64% "c0476.dat"

theorem checked476 : tested item476 3833111993472 := by
  constructor <;> decide +kernel

#print axioms checked476

end CollatzLocal.Frugal.Gain.Books.Archive
end
