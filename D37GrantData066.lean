module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item595 : Nat → Nat := table64% "c0595.dat"

theorem checked595 : tested item595 1131319869184 := by
  constructor <;> decide +kernel

noncomputable def item596 : Nat → Nat := table64% "c0596.dat"

theorem checked596 : tested item596 1668882253920 := by
  constructor <;> decide +kernel

noncomputable def item598 : Nat → Nat := table64% "c0598.dat"

theorem checked598 : tested item598 3670627686976 := by
  constructor <;> decide +kernel

noncomputable def item599 : Nat → Nat := table64% "c0599.dat"

theorem checked599 : tested item599 626968293792 := by
  constructor <;> decide +kernel

noncomputable def item601 : Nat → Nat := table64% "c0601.dat"

theorem checked601 : tested item601 872135902240 := by
  constructor <;> decide +kernel

noncomputable def item602 : Nat → Nat := table64% "c0602.dat"

theorem checked602 : tested item602 771327944944 := by
  constructor <;> decide +kernel

#print axioms checked602

end CollatzLocal.Frugal.Gain.Books.Archive
end
