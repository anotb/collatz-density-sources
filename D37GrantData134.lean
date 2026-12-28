module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1207 : Nat → Nat := table64% "c1207.dat"

theorem checked1207 : tested item1207 1407114943008 := by
  constructor <;> decide +kernel

noncomputable def item1208 : Nat → Nat := table64% "c1208.dat"

theorem checked1208 : tested item1208 4890107866368 := by
  constructor <;> decide +kernel

noncomputable def item1210 : Nat → Nat := table64% "c1210.dat"

theorem checked1210 : tested item1210 3689591475712 := by
  constructor <;> decide +kernel

noncomputable def item1211 : Nat → Nat := table64% "c1211.dat"

theorem checked1211 : tested item1211 666742614688 := by
  constructor <;> decide +kernel

noncomputable def item1213 : Nat → Nat := table64% "c1213.dat"

theorem checked1213 : tested item1213 2921654995296 := by
  constructor <;> decide +kernel

noncomputable def item1214 : Nat → Nat := table64% "c1214.dat"

theorem checked1214 : tested item1214 3344024035264 := by
  constructor <;> decide +kernel

#print axioms checked1214

end CollatzLocal.Frugal.Gain.Books.Archive
end
