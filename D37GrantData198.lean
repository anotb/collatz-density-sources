module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1783 : Nat → Nat := table64% "c1783.dat"

theorem checked1783 : tested item1783 2136777809632 := by
  constructor <;> decide +kernel

noncomputable def item1784 : Nat → Nat := table64% "c1784.dat"

theorem checked1784 : tested item1784 1328755556224 := by
  constructor <;> decide +kernel

noncomputable def item1786 : Nat → Nat := table64% "c1786.dat"

theorem checked1786 : tested item1786 1084976056960 := by
  constructor <;> decide +kernel

noncomputable def item1787 : Nat → Nat := table64% "c1787.dat"

theorem checked1787 : tested item1787 985515035648 := by
  constructor <;> decide +kernel

noncomputable def item1789 : Nat → Nat := table64% "c1789.dat"

theorem checked1789 : tested item1789 699285311104 := by
  constructor <;> decide +kernel

noncomputable def item1790 : Nat → Nat := table64% "c1790.dat"

theorem checked1790 : tested item1790 1133043788352 := by
  constructor <;> decide +kernel

#print axioms checked1790

end CollatzLocal.Frugal.Gain.Books.Archive
end
