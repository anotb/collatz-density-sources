module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2152 : Nat → Nat := table64% "c2152.dat"

theorem checked2152 : tested item2152 1133940944640 := by
  constructor <;> decide +kernel

noncomputable def item2153 : Nat → Nat := table64% "c2153.dat"

theorem checked2153 : tested item2153 5744357420992 := by
  constructor <;> decide +kernel

noncomputable def item2155 : Nat → Nat := table64% "c2155.dat"

theorem checked2155 : tested item2155 1237320304544 := by
  constructor <;> decide +kernel

noncomputable def item2156 : Nat → Nat := table64% "c2156.dat"

theorem checked2156 : tested item2156 491454162016 := by
  constructor <;> decide +kernel

noncomputable def item2158 : Nat → Nat := table64% "c2158.dat"

theorem checked2158 : tested item2158 816924958416 := by
  constructor <;> decide +kernel

noncomputable def item2159 : Nat → Nat := table64% "c2159.dat"

theorem checked2159 : tested item2159 1718498955904 := by
  constructor <;> decide +kernel

#print axioms checked2159

end CollatzLocal.Frugal.Gain.Books.Archive
end
