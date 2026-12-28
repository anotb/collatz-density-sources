module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item937 : Nat → Nat := table64% "c0937.dat"

theorem checked937 : tested item937 1023963362080 := by
  constructor <;> decide +kernel

noncomputable def item938 : Nat → Nat := table64% "c0938.dat"

theorem checked938 : tested item938 2760086578496 := by
  constructor <;> decide +kernel

noncomputable def item940 : Nat → Nat := table64% "c0940.dat"

theorem checked940 : tested item940 3092772580480 := by
  constructor <;> decide +kernel

noncomputable def item941 : Nat → Nat := table64% "c0941.dat"

theorem checked941 : tested item941 462203142304 := by
  constructor <;> decide +kernel

noncomputable def item943 : Nat → Nat := table64% "c0943.dat"

theorem checked943 : tested item943 722247098864 := by
  constructor <;> decide +kernel

noncomputable def item944 : Nat → Nat := table64% "c0944.dat"

theorem checked944 : tested item944 2288952050944 := by
  constructor <;> decide +kernel

#print axioms checked944

end CollatzLocal.Frugal.Gain.Books.Archive
end
