module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item55 : Nat → Nat := table64% "c0055.dat"

theorem checked55 : tested item55 919917952864 := by
  constructor <;> decide +kernel

noncomputable def item56 : Nat → Nat := table64% "c0056.dat"

theorem checked56 : tested item56 2072965939520 := by
  constructor <;> decide +kernel

noncomputable def item58 : Nat → Nat := table64% "c0058.dat"

theorem checked58 : tested item58 2319808366464 := by
  constructor <;> decide +kernel

noncomputable def item59 : Nat → Nat := table64% "c0059.dat"

theorem checked59 : tested item59 1256143364224 := by
  constructor <;> decide +kernel

noncomputable def item61 : Nat → Nat := table64% "c0061.dat"

theorem checked61 : tested item61 931722531232 := by
  constructor <;> decide +kernel

noncomputable def item62 : Nat → Nat := table64% "c0062.dat"

theorem checked62 : tested item62 1653856658112 := by
  constructor <;> decide +kernel

#print axioms checked62

end CollatzLocal.Frugal.Gain.Books.Archive
end
