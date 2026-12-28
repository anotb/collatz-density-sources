module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item838 : Nat → Nat := table64% "c0838.dat"

theorem checked838 : tested item838 1392096652800 := by
  constructor <;> decide +kernel

noncomputable def item839 : Nat → Nat := table64% "c0839.dat"

theorem checked839 : tested item839 1274487505952 := by
  constructor <;> decide +kernel

noncomputable def item841 : Nat → Nat := table64% "c0841.dat"

theorem checked841 : tested item841 1502686831488 := by
  constructor <;> decide +kernel

noncomputable def item842 : Nat → Nat := table64% "c0842.dat"

theorem checked842 : tested item842 837709619344 := by
  constructor <;> decide +kernel

noncomputable def item844 : Nat → Nat := table64% "c0844.dat"

theorem checked844 : tested item844 754213048144 := by
  constructor <;> decide +kernel

noncomputable def item845 : Nat → Nat := table64% "c0845.dat"

theorem checked845 : tested item845 840543830944 := by
  constructor <;> decide +kernel

#print axioms checked845

end CollatzLocal.Frugal.Gain.Books.Archive
end
