module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1054 : Nat → Nat := table64% "c1054.dat"

theorem checked1054 : tested item1054 1646849112448 := by
  constructor <;> decide +kernel

noncomputable def item1055 : Nat → Nat := table64% "c1055.dat"

theorem checked1055 : tested item1055 1627998195520 := by
  constructor <;> decide +kernel

noncomputable def item1057 : Nat → Nat := table64% "c1057.dat"

theorem checked1057 : tested item1057 1211195419392 := by
  constructor <;> decide +kernel

noncomputable def item1058 : Nat → Nat := table64% "c1058.dat"

theorem checked1058 : tested item1058 1184735668384 := by
  constructor <;> decide +kernel

noncomputable def item1060 : Nat → Nat := table64% "c1060.dat"

theorem checked1060 : tested item1060 764086646912 := by
  constructor <;> decide +kernel

noncomputable def item1061 : Nat → Nat := table64% "c1061.dat"

theorem checked1061 : tested item1061 1613946402400 := by
  constructor <;> decide +kernel

#print axioms checked1061

end CollatzLocal.Frugal.Gain.Books.Archive
end
