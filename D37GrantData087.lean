module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item784 : Nat → Nat := table64% "c0784.dat"

theorem checked784 : tested item784 905145974512 := by
  constructor <;> decide +kernel

noncomputable def item785 : Nat → Nat := table64% "c0785.dat"

theorem checked785 : tested item785 2395354768192 := by
  constructor <;> decide +kernel

noncomputable def item787 : Nat → Nat := table64% "c0787.dat"

theorem checked787 : tested item787 1892159986784 := by
  constructor <;> decide +kernel

noncomputable def item788 : Nat → Nat := table64% "c0788.dat"

theorem checked788 : tested item788 1023036064080 := by
  constructor <;> decide +kernel

noncomputable def item790 : Nat → Nat := table64% "c0790.dat"

theorem checked790 : tested item790 1120056068672 := by
  constructor <;> decide +kernel

noncomputable def item791 : Nat → Nat := table64% "c0791.dat"

theorem checked791 : tested item791 1983876130912 := by
  constructor <;> decide +kernel

#print axioms checked791

end CollatzLocal.Frugal.Gain.Books.Archive
end
