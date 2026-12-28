module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2134 : Nat → Nat := table64% "c2134.dat"

theorem checked2134 : tested item2134 2029573756928 := by
  constructor <;> decide +kernel

noncomputable def item2135 : Nat → Nat := table64% "c2135.dat"

theorem checked2135 : tested item2135 1443009522016 := by
  constructor <;> decide +kernel

noncomputable def item2137 : Nat → Nat := table64% "c2137.dat"

theorem checked2137 : tested item2137 1294704522272 := by
  constructor <;> decide +kernel

noncomputable def item2138 : Nat → Nat := table64% "c2138.dat"

theorem checked2138 : tested item2138 1172079956048 := by
  constructor <;> decide +kernel

noncomputable def item2140 : Nat → Nat := table64% "c2140.dat"

theorem checked2140 : tested item2140 1749012512928 := by
  constructor <;> decide +kernel

noncomputable def item2141 : Nat → Nat := table64% "c2141.dat"

theorem checked2141 : tested item2141 985349709712 := by
  constructor <;> decide +kernel

#print axioms checked2141

end CollatzLocal.Frugal.Gain.Books.Archive
end
