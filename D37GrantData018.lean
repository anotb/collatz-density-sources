module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item163 : Nat → Nat := table64% "c0163.dat"

theorem checked163 : tested item163 1031297113632 := by
  constructor <;> decide +kernel

noncomputable def item164 : Nat → Nat := table64% "c0164.dat"

theorem checked164 : tested item164 2288825648960 := by
  constructor <;> decide +kernel

noncomputable def item166 : Nat → Nat := table64% "c0166.dat"

theorem checked166 : tested item166 1671340650240 := by
  constructor <;> decide +kernel

noncomputable def item167 : Nat → Nat := table64% "c0167.dat"

theorem checked167 : tested item167 3000711673856 := by
  constructor <;> decide +kernel

noncomputable def item169 : Nat → Nat := table64% "c0169.dat"

theorem checked169 : tested item169 818392241856 := by
  constructor <;> decide +kernel

noncomputable def item170 : Nat → Nat := table64% "c0170.dat"

theorem checked170 : tested item170 1361185297568 := by
  constructor <;> decide +kernel

#print axioms checked170

end CollatzLocal.Frugal.Gain.Books.Archive
end
