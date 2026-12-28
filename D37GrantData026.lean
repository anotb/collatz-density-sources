module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item235 : Nat → Nat := table64% "c0235.dat"

theorem checked235 : tested item235 1161431171808 := by
  constructor <;> decide +kernel

noncomputable def item236 : Nat → Nat := table64% "c0236.dat"

theorem checked236 : tested item236 4184794656128 := by
  constructor <;> decide +kernel

noncomputable def item238 : Nat → Nat := table64% "c0238.dat"

theorem checked238 : tested item238 2293619309024 := by
  constructor <;> decide +kernel

noncomputable def item239 : Nat → Nat := table64% "c0239.dat"

theorem checked239 : tested item239 664929097328 := by
  constructor <;> decide +kernel

noncomputable def item241 : Nat → Nat := table64% "c0241.dat"

theorem checked241 : tested item241 1085421891136 := by
  constructor <;> decide +kernel

noncomputable def item242 : Nat → Nat := table64% "c0242.dat"

theorem checked242 : tested item242 18024807373056 := by
  constructor <;> decide +kernel

#print axioms checked242

end CollatzLocal.Frugal.Gain.Books.Archive
end
