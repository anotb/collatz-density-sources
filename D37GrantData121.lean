module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1090 : Nat → Nat := table64% "c1090.dat"

theorem checked1090 : tested item1090 3267418288704 := by
  constructor <;> decide +kernel

noncomputable def item1091 : Nat → Nat := table64% "c1091.dat"

theorem checked1091 : tested item1091 2122206540320 := by
  constructor <;> decide +kernel

noncomputable def item1093 : Nat → Nat := table64% "c1093.dat"

theorem checked1093 : tested item1093 17677729179136 := by
  constructor <;> decide +kernel

noncomputable def item1094 : Nat → Nat := table64% "c1094.dat"

theorem checked1094 : tested item1094 732685039552 := by
  constructor <;> decide +kernel

noncomputable def item1096 : Nat → Nat := table64% "c1096.dat"

theorem checked1096 : tested item1096 818138728080 := by
  constructor <;> decide +kernel

noncomputable def item1097 : Nat → Nat := table64% "c1097.dat"

theorem checked1097 : tested item1097 3653797047232 := by
  constructor <;> decide +kernel

#print axioms checked1097

end CollatzLocal.Frugal.Gain.Books.Archive
end
