module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1252 : Nat → Nat := table64% "c1252.dat"

theorem checked1252 : tested item1252 1943862020544 := by
  constructor <;> decide +kernel

noncomputable def item1253 : Nat → Nat := table64% "c1253.dat"

theorem checked1253 : tested item1253 2574443849664 := by
  constructor <;> decide +kernel

noncomputable def item1255 : Nat → Nat := table64% "c1255.dat"

theorem checked1255 : tested item1255 3402435252416 := by
  constructor <;> decide +kernel

noncomputable def item1256 : Nat → Nat := table64% "c1256.dat"

theorem checked1256 : tested item1256 1687464199520 := by
  constructor <;> decide +kernel

noncomputable def item1258 : Nat → Nat := table64% "c1258.dat"

theorem checked1258 : tested item1258 1325022194048 := by
  constructor <;> decide +kernel

noncomputable def item1259 : Nat → Nat := table64% "c1259.dat"

theorem checked1259 : tested item1259 1911351185216 := by
  constructor <;> decide +kernel

#print axioms checked1259

end CollatzLocal.Frugal.Gain.Books.Archive
end
