module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1963 : Nat → Nat := table64% "c1963.dat"

theorem checked1963 : tested item1963 2053132116160 := by
  constructor <;> decide +kernel

noncomputable def item1964 : Nat → Nat := table64% "c1964.dat"

theorem checked1964 : tested item1964 3694817709376 := by
  constructor <;> decide +kernel

noncomputable def item1966 : Nat → Nat := table64% "c1966.dat"

theorem checked1966 : tested item1966 1307865264864 := by
  constructor <;> decide +kernel

noncomputable def item1967 : Nat → Nat := table64% "c1967.dat"

theorem checked1967 : tested item1967 518564036088 := by
  constructor <;> decide +kernel

noncomputable def item1969 : Nat → Nat := table64% "c1969.dat"

theorem checked1969 : tested item1969 1922143096032 := by
  constructor <;> decide +kernel

noncomputable def item1970 : Nat → Nat := table64% "c1970.dat"

theorem checked1970 : tested item1970 2746114717824 := by
  constructor <;> decide +kernel

#print axioms checked1970

end CollatzLocal.Frugal.Gain.Books.Archive
end
