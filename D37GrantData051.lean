module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item460 : Nat → Nat := table64% "c0460.dat"

theorem checked460 : tested item460 716874165360 := by
  constructor <;> decide +kernel

noncomputable def item461 : Nat → Nat := table64% "c0461.dat"

theorem checked461 : tested item461 3011550028800 := by
  constructor <;> decide +kernel

noncomputable def item463 : Nat → Nat := table64% "c0463.dat"

theorem checked463 : tested item463 2739289627648 := by
  constructor <;> decide +kernel

noncomputable def item464 : Nat → Nat := table64% "c0464.dat"

theorem checked464 : tested item464 629771594704 := by
  constructor <;> decide +kernel

noncomputable def item466 : Nat → Nat := table64% "c0466.dat"

theorem checked466 : tested item466 956126970352 := by
  constructor <;> decide +kernel

noncomputable def item467 : Nat → Nat := table64% "c0467.dat"

theorem checked467 : tested item467 1193156297600 := by
  constructor <;> decide +kernel

#print axioms checked467

end CollatzLocal.Frugal.Gain.Books.Archive
end
