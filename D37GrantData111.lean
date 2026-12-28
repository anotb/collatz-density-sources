module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1000 : Nat → Nat := table64% "c1000.dat"

theorem checked1000 : tested item1000 3215407866240 := by
  constructor <;> decide +kernel

noncomputable def item1001 : Nat → Nat := table64% "c1001.dat"

theorem checked1001 : tested item1001 1685944019008 := by
  constructor <;> decide +kernel

noncomputable def item1003 : Nat → Nat := table64% "c1003.dat"

theorem checked1003 : tested item1003 1645828255424 := by
  constructor <;> decide +kernel

noncomputable def item1004 : Nat → Nat := table64% "c1004.dat"

theorem checked1004 : tested item1004 1081183803024 := by
  constructor <;> decide +kernel

noncomputable def item1006 : Nat → Nat := table64% "c1006.dat"

theorem checked1006 : tested item1006 2094588378368 := by
  constructor <;> decide +kernel

noncomputable def item1007 : Nat → Nat := table64% "c1007.dat"

theorem checked1007 : tested item1007 638690113968 := by
  constructor <;> decide +kernel

#print axioms checked1007

end CollatzLocal.Frugal.Gain.Books.Archive
end
