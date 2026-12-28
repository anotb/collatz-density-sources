module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item10 : Nat → Nat := table64% "c0010.dat"

theorem checked10 : tested item10 1850430908640 := by
  constructor <;> decide +kernel

noncomputable def item11 : Nat → Nat := table64% "c0011.dat"

theorem checked11 : tested item11 1423757629472 := by
  constructor <;> decide +kernel

noncomputable def item13 : Nat → Nat := table64% "c0013.dat"

theorem checked13 : tested item13 1923161783680 := by
  constructor <;> decide +kernel

noncomputable def item14 : Nat → Nat := table64% "c0014.dat"

theorem checked14 : tested item14 709453553152 := by
  constructor <;> decide +kernel

noncomputable def item16 : Nat → Nat := table64% "c0016.dat"

theorem checked16 : tested item16 652930743168 := by
  constructor <;> decide +kernel

noncomputable def item17 : Nat → Nat := table64% "c0017.dat"

theorem checked17 : tested item17 2147714793792 := by
  constructor <;> decide +kernel

#print axioms checked17

end CollatzLocal.Frugal.Gain.Books.Archive
end
