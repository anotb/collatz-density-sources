module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2179 : Nat → Nat := table64% "c2179.dat"

theorem checked2179 : tested item2179 778818590400 := by
  constructor <;> decide +kernel

noncomputable def item2180 : Nat → Nat := table64% "c2180.dat"

theorem checked2180 : tested item2180 6072737807104 := by
  constructor <;> decide +kernel

noncomputable def item2182 : Nat → Nat := table64% "c2182.dat"

theorem checked2182 : tested item2182 3758110930816 := by
  constructor <;> decide +kernel

noncomputable def item2183 : Nat → Nat := table64% "c2183.dat"

theorem checked2183 : tested item2183 584685659904 := by
  constructor <;> decide +kernel

noncomputable def item2185 : Nat → Nat := table64% "c2185.dat"

theorem checked2185 : tested item2185 1815149329568 := by
  constructor <;> decide +kernel

noncomputable def item2186 : Nat → Nat := table64% "c2186.dat"

theorem checked2186 : tested item2186 22307622865664 := by
  constructor <;> decide +kernel

#print axioms checked2186

end CollatzLocal.Frugal.Gain.Books.Archive
end
