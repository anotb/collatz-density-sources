module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1036 : Nat → Nat := table64% "c1036.dat"

theorem checked1036 : tested item1036 1529445891936 := by
  constructor <;> decide +kernel

noncomputable def item1037 : Nat → Nat := table64% "c1037.dat"

theorem checked1037 : tested item1037 1775289965920 := by
  constructor <;> decide +kernel

noncomputable def item1039 : Nat → Nat := table64% "c1039.dat"

theorem checked1039 : tested item1039 1649785536160 := by
  constructor <;> decide +kernel

noncomputable def item1040 : Nat → Nat := table64% "c1040.dat"

theorem checked1040 : tested item1040 791286135728 := by
  constructor <;> decide +kernel

noncomputable def item1042 : Nat → Nat := table64% "c1042.dat"

theorem checked1042 : tested item1042 1776921036768 := by
  constructor <;> decide +kernel

noncomputable def item1043 : Nat → Nat := table64% "c1043.dat"

theorem checked1043 : tested item1043 6500993761664 := by
  constructor <;> decide +kernel

#print axioms checked1043

end CollatzLocal.Frugal.Gain.Books.Archive
end
