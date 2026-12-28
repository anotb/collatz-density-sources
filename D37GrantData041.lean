module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item370 : Nat → Nat := table64% "c0370.dat"

theorem checked370 : tested item370 739698630864 := by
  constructor <;> decide +kernel

noncomputable def item371 : Nat → Nat := table64% "c0371.dat"

theorem checked371 : tested item371 2431436203648 := by
  constructor <;> decide +kernel

noncomputable def item373 : Nat → Nat := table64% "c0373.dat"

theorem checked373 : tested item373 1094552046112 := by
  constructor <;> decide +kernel

noncomputable def item374 : Nat → Nat := table64% "c0374.dat"

theorem checked374 : tested item374 745071325728 := by
  constructor <;> decide +kernel

noncomputable def item376 : Nat → Nat := table64% "c0376.dat"

theorem checked376 : tested item376 855176661152 := by
  constructor <;> decide +kernel

noncomputable def item377 : Nat → Nat := table64% "c0377.dat"

theorem checked377 : tested item377 5284398695232 := by
  constructor <;> decide +kernel

#print axioms checked377

end CollatzLocal.Frugal.Gain.Books.Archive
end
