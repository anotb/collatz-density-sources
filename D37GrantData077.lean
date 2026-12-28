module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item694 : Nat → Nat := table64% "c0694.dat"

theorem checked694 : tested item694 678984229552 := by
  constructor <;> decide +kernel

noncomputable def item695 : Nat → Nat := table64% "c0695.dat"

theorem checked695 : tested item695 4242185279296 := by
  constructor <;> decide +kernel

noncomputable def item697 : Nat → Nat := table64% "c0697.dat"

theorem checked697 : tested item697 1244162965312 := by
  constructor <;> decide +kernel

noncomputable def item698 : Nat → Nat := table64% "c0698.dat"

theorem checked698 : tested item698 771307756128 := by
  constructor <;> decide +kernel

noncomputable def item700 : Nat → Nat := table64% "c0700.dat"

theorem checked700 : tested item700 953177330464 := by
  constructor <;> decide +kernel

noncomputable def item701 : Nat → Nat := table64% "c0701.dat"

theorem checked701 : tested item701 2492295545440 := by
  constructor <;> decide +kernel

#print axioms checked701

end CollatzLocal.Frugal.Gain.Books.Archive
end
