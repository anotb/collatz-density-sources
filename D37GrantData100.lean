module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item901 : Nat → Nat := table64% "c0901.dat"

theorem checked901 : tested item901 1931195283584 := by
  constructor <;> decide +kernel

noncomputable def item902 : Nat → Nat := table64% "c0902.dat"

theorem checked902 : tested item902 1371649350560 := by
  constructor <;> decide +kernel

noncomputable def item904 : Nat → Nat := table64% "c0904.dat"

theorem checked904 : tested item904 3057058809536 := by
  constructor <;> decide +kernel

noncomputable def item905 : Nat → Nat := table64% "c0905.dat"

theorem checked905 : tested item905 912412733440 := by
  constructor <;> decide +kernel

noncomputable def item907 : Nat → Nat := table64% "c0907.dat"

theorem checked907 : tested item907 878420988032 := by
  constructor <;> decide +kernel

noncomputable def item908 : Nat → Nat := table64% "c0908.dat"

theorem checked908 : tested item908 2767312854080 := by
  constructor <;> decide +kernel

#print axioms checked908

end CollatzLocal.Frugal.Gain.Books.Archive
end
