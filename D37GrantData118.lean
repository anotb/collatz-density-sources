module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1063 : Nat → Nat := table64% "c1063.dat"

theorem checked1063 : tested item1063 4063094835712 := by
  constructor <;> decide +kernel

noncomputable def item1064 : Nat → Nat := table64% "c1064.dat"

theorem checked1064 : tested item1064 2040931125760 := by
  constructor <;> decide +kernel

noncomputable def item1066 : Nat → Nat := table64% "c1066.dat"

theorem checked1066 : tested item1066 3528805082048 := by
  constructor <;> decide +kernel

noncomputable def item1067 : Nat → Nat := table64% "c1067.dat"

theorem checked1067 : tested item1067 1114441024160 := by
  constructor <;> decide +kernel

noncomputable def item1069 : Nat → Nat := table64% "c1069.dat"

theorem checked1069 : tested item1069 877885047808 := by
  constructor <;> decide +kernel

noncomputable def item1070 : Nat → Nat := table64% "c1070.dat"

theorem checked1070 : tested item1070 2038339716736 := by
  constructor <;> decide +kernel

#print axioms checked1070

end CollatzLocal.Frugal.Gain.Books.Archive
end
