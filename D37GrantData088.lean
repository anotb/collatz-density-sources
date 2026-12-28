module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item793 : Nat → Nat := table64% "c0793.dat"

theorem checked793 : tested item793 1129307472800 := by
  constructor <;> decide +kernel

noncomputable def item794 : Nat → Nat := table64% "c0794.dat"

theorem checked794 : tested item794 1601982252800 := by
  constructor <;> decide +kernel

noncomputable def item796 : Nat → Nat := table64% "c0796.dat"

theorem checked796 : tested item796 2046028070656 := by
  constructor <;> decide +kernel

noncomputable def item797 : Nat → Nat := table64% "c0797.dat"

theorem checked797 : tested item797 1233637460272 := by
  constructor <;> decide +kernel

noncomputable def item799 : Nat → Nat := table64% "c0799.dat"

theorem checked799 : tested item799 990642070368 := by
  constructor <;> decide +kernel

noncomputable def item800 : Nat → Nat := table64% "c0800.dat"

theorem checked800 : tested item800 4579958472256 := by
  constructor <;> decide +kernel

#print axioms checked800

end CollatzLocal.Frugal.Gain.Books.Archive
end
