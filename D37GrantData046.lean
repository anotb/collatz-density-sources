module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item415 : Nat → Nat := table64% "c0415.dat"

theorem checked415 : tested item415 2312874543456 := by
  constructor <;> decide +kernel

noncomputable def item416 : Nat → Nat := table64% "c0416.dat"

theorem checked416 : tested item416 2338740813120 := by
  constructor <;> decide +kernel

noncomputable def item418 : Nat → Nat := table64% "c0418.dat"

theorem checked418 : tested item418 3350090087488 := by
  constructor <;> decide +kernel

noncomputable def item419 : Nat → Nat := table64% "c0419.dat"

theorem checked419 : tested item419 928254714048 := by
  constructor <;> decide +kernel

noncomputable def item421 : Nat → Nat := table64% "c0421.dat"

theorem checked421 : tested item421 724793561680 := by
  constructor <;> decide +kernel

noncomputable def item422 : Nat → Nat := table64% "c0422.dat"

theorem checked422 : tested item422 4001779401728 := by
  constructor <;> decide +kernel

#print axioms checked422

end CollatzLocal.Frugal.Gain.Books.Archive
end
