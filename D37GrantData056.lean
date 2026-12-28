module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item505 : Nat → Nat := table64% "c0505.dat"

theorem checked505 : tested item505 1492213127264 := by
  constructor <;> decide +kernel

noncomputable def item506 : Nat → Nat := table64% "c0506.dat"

theorem checked506 : tested item506 6556682650752 := by
  constructor <;> decide +kernel

noncomputable def item508 : Nat → Nat := table64% "c0508.dat"

theorem checked508 : tested item508 1605447989888 := by
  constructor <;> decide +kernel

noncomputable def item509 : Nat → Nat := table64% "c0509.dat"

theorem checked509 : tested item509 465227574832 := by
  constructor <;> decide +kernel

noncomputable def item511 : Nat → Nat := table64% "c0511.dat"

theorem checked511 : tested item511 1407598908064 := by
  constructor <;> decide +kernel

noncomputable def item512 : Nat → Nat := table64% "c0512.dat"

theorem checked512 : tested item512 3509234005184 := by
  constructor <;> decide +kernel

#print axioms checked512

end CollatzLocal.Frugal.Gain.Books.Archive
end
