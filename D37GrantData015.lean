module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item136 : Nat → Nat := table64% "c0136.dat"

theorem checked136 : tested item136 1521144465056 := by
  constructor <;> decide +kernel

noncomputable def item137 : Nat → Nat := table64% "c0137.dat"

theorem checked137 : tested item137 9635681956096 := by
  constructor <;> decide +kernel

noncomputable def item139 : Nat → Nat := table64% "c0139.dat"

theorem checked139 : tested item139 1514202332000 := by
  constructor <;> decide +kernel

noncomputable def item140 : Nat → Nat := table64% "c0140.dat"

theorem checked140 : tested item140 659950457088 := by
  constructor <;> decide +kernel

noncomputable def item142 : Nat → Nat := table64% "c0142.dat"

theorem checked142 : tested item142 897520287360 := by
  constructor <;> decide +kernel

noncomputable def item143 : Nat → Nat := table64% "c0143.dat"

theorem checked143 : tested item143 2086591394656 := by
  constructor <;> decide +kernel

#print axioms checked143

end CollatzLocal.Frugal.Gain.Books.Archive
end
