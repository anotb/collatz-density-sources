module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item883 : Nat → Nat := table64% "c0883.dat"

theorem checked883 : tested item883 1384488920288 := by
  constructor <;> decide +kernel

noncomputable def item884 : Nat → Nat := table64% "c0884.dat"

theorem checked884 : tested item884 4100765473472 := by
  constructor <;> decide +kernel

noncomputable def item886 : Nat → Nat := table64% "c0886.dat"

theorem checked886 : tested item886 2600072076736 := by
  constructor <;> decide +kernel

noncomputable def item887 : Nat → Nat := table64% "c0887.dat"

theorem checked887 : tested item887 566267094992 := by
  constructor <;> decide +kernel

noncomputable def item889 : Nat → Nat := table64% "c0889.dat"

theorem checked889 : tested item889 1160150058848 := by
  constructor <;> decide +kernel

noncomputable def item890 : Nat → Nat := table64% "c0890.dat"

theorem checked890 : tested item890 18023338702592 := by
  constructor <;> decide +kernel

#print axioms checked890

end CollatzLocal.Frugal.Gain.Books.Archive
end
