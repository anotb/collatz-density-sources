module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2170 : Nat → Nat := table64% "c2170.dat"

theorem checked2170 : tested item2170 3135121281536 := by
  constructor <;> decide +kernel

noncomputable def item2171 : Nat → Nat := table64% "c2171.dat"

theorem checked2171 : tested item2171 1306672964960 := by
  constructor <;> decide +kernel

noncomputable def item2173 : Nat → Nat := table64% "c2173.dat"

theorem checked2173 : tested item2173 2441019221376 := by
  constructor <;> decide +kernel

noncomputable def item2174 : Nat → Nat := table64% "c2174.dat"

theorem checked2174 : tested item2174 622700431264 := by
  constructor <;> decide +kernel

noncomputable def item2176 : Nat → Nat := table64% "c2176.dat"

theorem checked2176 : tested item2176 899427429120 := by
  constructor <;> decide +kernel

noncomputable def item2177 : Nat → Nat := table64% "c2177.dat"

theorem checked2177 : tested item2177 6623260568192 := by
  constructor <;> decide +kernel

#print axioms checked2177

end CollatzLocal.Frugal.Gain.Books.Archive
end
