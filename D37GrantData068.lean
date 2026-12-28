module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item613 : Nat → Nat := table64% "c0613.dat"

theorem checked613 : tested item613 758332126128 := by
  constructor <;> decide +kernel

noncomputable def item614 : Nat → Nat := table64% "c0614.dat"

theorem checked614 : tested item614 2934717139264 := by
  constructor <;> decide +kernel

noncomputable def item616 : Nat → Nat := table64% "c0616.dat"

theorem checked616 : tested item616 1374122793664 := by
  constructor <;> decide +kernel

noncomputable def item617 : Nat → Nat := table64% "c0617.dat"

theorem checked617 : tested item617 651924613056 := by
  constructor <;> decide +kernel

noncomputable def item619 : Nat → Nat := table64% "c0619.dat"

theorem checked619 : tested item619 791143216432 := by
  constructor <;> decide +kernel

noncomputable def item620 : Nat → Nat := table64% "c0620.dat"

theorem checked620 : tested item620 1806909649696 := by
  constructor <;> decide +kernel

#print axioms checked620

end CollatzLocal.Frugal.Gain.Books.Archive
end
