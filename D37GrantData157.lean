module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1414 : Nat → Nat := table64% "c1414.dat"

theorem checked1414 : tested item1414 1993103534976 := by
  constructor <;> decide +kernel

noncomputable def item1415 : Nat → Nat := table64% "c1415.dat"

theorem checked1415 : tested item1415 1132843795168 := by
  constructor <;> decide +kernel

noncomputable def item1417 : Nat → Nat := table64% "c1417.dat"

theorem checked1417 : tested item1417 3649886169408 := by
  constructor <;> decide +kernel

noncomputable def item1418 : Nat → Nat := table64% "c1418.dat"

theorem checked1418 : tested item1418 741225198976 := by
  constructor <;> decide +kernel

noncomputable def item1420 : Nat → Nat := table64% "c1420.dat"

theorem checked1420 : tested item1420 1109285051520 := by
  constructor <;> decide +kernel

noncomputable def item1421 : Nat → Nat := table64% "c1421.dat"

theorem checked1421 : tested item1421 3966387076736 := by
  constructor <;> decide +kernel

#print axioms checked1421

end CollatzLocal.Frugal.Gain.Books.Archive
end
