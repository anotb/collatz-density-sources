module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1162 : Nat → Nat := table64% "c1162.dat"

theorem checked1162 : tested item1162 5148385331456 := by
  constructor <;> decide +kernel

noncomputable def item1163 : Nat → Nat := table64% "c1163.dat"

theorem checked1163 : tested item1163 1402380323200 := by
  constructor <;> decide +kernel

noncomputable def item1165 : Nat → Nat := table64% "c1165.dat"

theorem checked1165 : tested item1165 1552080850048 := by
  constructor <;> decide +kernel

noncomputable def item1166 : Nat → Nat := table64% "c1166.dat"

theorem checked1166 : tested item1166 699004628352 := by
  constructor <;> decide +kernel

noncomputable def item1168 : Nat → Nat := table64% "c1168.dat"

theorem checked1168 : tested item1168 898968756944 := by
  constructor <;> decide +kernel

noncomputable def item1169 : Nat → Nat := table64% "c1169.dat"

theorem checked1169 : tested item1169 1081884519104 := by
  constructor <;> decide +kernel

#print axioms checked1169

end CollatzLocal.Frugal.Gain.Books.Archive
end
