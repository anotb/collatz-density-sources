module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item271 : Nat → Nat := table64% "c0271.dat"

theorem checked271 : tested item271 2351506253632 := by
  constructor <;> decide +kernel

noncomputable def item272 : Nat → Nat := table64% "c0272.dat"

theorem checked272 : tested item272 2178784948416 := by
  constructor <;> decide +kernel

noncomputable def item274 : Nat → Nat := table64% "c0274.dat"

theorem checked274 : tested item274 1592689457504 := by
  constructor <;> decide +kernel

noncomputable def item275 : Nat → Nat := table64% "c0275.dat"

theorem checked275 : tested item275 781188383504 := by
  constructor <;> decide +kernel

noncomputable def item277 : Nat → Nat := table64% "c0277.dat"

theorem checked277 : tested item277 1107649726208 := by
  constructor <;> decide +kernel

noncomputable def item278 : Nat → Nat := table64% "c0278.dat"

theorem checked278 : tested item278 793391816992 := by
  constructor <;> decide +kernel

#print axioms checked278

end CollatzLocal.Frugal.Gain.Books.Archive
end
