module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item397 : Nat → Nat := table64% "c0397.dat"

theorem checked397 : tested item397 1237797520928 := by
  constructor <;> decide +kernel

noncomputable def item398 : Nat → Nat := table64% "c0398.dat"

theorem checked398 : tested item398 2379110982976 := by
  constructor <;> decide +kernel

noncomputable def item400 : Nat → Nat := table64% "c0400.dat"

theorem checked400 : tested item400 2763731092608 := by
  constructor <;> decide +kernel

noncomputable def item401 : Nat → Nat := table64% "c0401.dat"

theorem checked401 : tested item401 575124625040 := by
  constructor <;> decide +kernel

noncomputable def item403 : Nat → Nat := table64% "c0403.dat"

theorem checked403 : tested item403 1201100795520 := by
  constructor <;> decide +kernel

noncomputable def item404 : Nat → Nat := table64% "c0404.dat"

theorem checked404 : tested item404 6351957832448 := by
  constructor <;> decide +kernel

#print axioms checked404

end CollatzLocal.Frugal.Gain.Books.Archive
end
