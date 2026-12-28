module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item856 : Nat → Nat := table64% "c0856.dat"

theorem checked856 : tested item856 838064280336 := by
  constructor <;> decide +kernel

noncomputable def item857 : Nat → Nat := table64% "c0857.dat"

theorem checked857 : tested item857 1983254474944 := by
  constructor <;> decide +kernel

noncomputable def item859 : Nat → Nat := table64% "c0859.dat"

theorem checked859 : tested item859 2081551454528 := by
  constructor <;> decide +kernel

noncomputable def item860 : Nat → Nat := table64% "c0860.dat"

theorem checked860 : tested item860 819529123648 := by
  constructor <;> decide +kernel

noncomputable def item862 : Nat → Nat := table64% "c0862.dat"

theorem checked862 : tested item862 920961501696 := by
  constructor <;> decide +kernel

noncomputable def item863 : Nat → Nat := table64% "c0863.dat"

theorem checked863 : tested item863 1753494077952 := by
  constructor <;> decide +kernel

#print axioms checked863

end CollatzLocal.Frugal.Gain.Books.Archive
end
