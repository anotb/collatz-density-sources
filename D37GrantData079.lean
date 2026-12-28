module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item712 : Nat → Nat := table64% "c0712.dat"

theorem checked712 : tested item712 1812686528256 := by
  constructor <;> decide +kernel

noncomputable def item713 : Nat → Nat := table64% "c0713.dat"

theorem checked713 : tested item713 1644201090368 := by
  constructor <;> decide +kernel

noncomputable def item715 : Nat → Nat := table64% "c0715.dat"

theorem checked715 : tested item715 2770591309440 := by
  constructor <;> decide +kernel

noncomputable def item716 : Nat → Nat := table64% "c0716.dat"

theorem checked716 : tested item716 662886580640 := by
  constructor <;> decide +kernel

noncomputable def item718 : Nat → Nat := table64% "c0718.dat"

theorem checked718 : tested item718 899534594128 := by
  constructor <;> decide +kernel

noncomputable def item719 : Nat → Nat := table64% "c0719.dat"

theorem checked719 : tested item719 10233919908096 := by
  constructor <;> decide +kernel

#print axioms checked719

end CollatzLocal.Frugal.Gain.Books.Archive
end
