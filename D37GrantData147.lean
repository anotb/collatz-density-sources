module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1324 : Nat → Nat := table64% "c1324.dat"

theorem checked1324 : tested item1324 1404042542048 := by
  constructor <;> decide +kernel

noncomputable def item1325 : Nat → Nat := table64% "c1325.dat"

theorem checked1325 : tested item1325 2194104890048 := by
  constructor <;> decide +kernel

noncomputable def item1327 : Nat → Nat := table64% "c1327.dat"

theorem checked1327 : tested item1327 1956512816160 := by
  constructor <;> decide +kernel

noncomputable def item1328 : Nat → Nat := table64% "c1328.dat"

theorem checked1328 : tested item1328 840901369824 := by
  constructor <;> decide +kernel

noncomputable def item1330 : Nat → Nat := table64% "c1330.dat"

theorem checked1330 : tested item1330 954917167872 := by
  constructor <;> decide +kernel

noncomputable def item1331 : Nat → Nat := table64% "c1331.dat"

theorem checked1331 : tested item1331 838058233472 := by
  constructor <;> decide +kernel

#print axioms checked1331

end CollatzLocal.Frugal.Gain.Books.Archive
end
