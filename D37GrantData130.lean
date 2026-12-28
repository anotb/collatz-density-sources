module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1171 : Nat → Nat := table64% "c1171.dat"

theorem checked1171 : tested item1171 3229112005952 := by
  constructor <;> decide +kernel

noncomputable def item1172 : Nat → Nat := table64% "c1172.dat"

theorem checked1172 : tested item1172 1470698398304 := by
  constructor <;> decide +kernel

noncomputable def item1174 : Nat → Nat := table64% "c1174.dat"

theorem checked1174 : tested item1174 5509826419456 := by
  constructor <;> decide +kernel

noncomputable def item1175 : Nat → Nat := table64% "c1175.dat"

theorem checked1175 : tested item1175 478077013648 := by
  constructor <;> decide +kernel

noncomputable def item1177 : Nat → Nat := table64% "c1177.dat"

theorem checked1177 : tested item1177 1864842828864 := by
  constructor <;> decide +kernel

noncomputable def item1178 : Nat → Nat := table64% "c1178.dat"

theorem checked1178 : tested item1178 3174920980672 := by
  constructor <;> decide +kernel

#print axioms checked1178

end CollatzLocal.Frugal.Gain.Books.Archive
end
