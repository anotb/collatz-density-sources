module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item649 : Nat → Nat := table64% "c0649.dat"

theorem checked649 : tested item649 2232941072448 := by
  constructor <;> decide +kernel

noncomputable def item650 : Nat → Nat := table64% "c0650.dat"

theorem checked650 : tested item650 5484238060800 := by
  constructor <;> decide +kernel

noncomputable def item652 : Nat → Nat := table64% "c0652.dat"

theorem checked652 : tested item652 1597322975232 := by
  constructor <;> decide +kernel

noncomputable def item653 : Nat → Nat := table64% "c0653.dat"

theorem checked653 : tested item653 1490912803520 := by
  constructor <;> decide +kernel

noncomputable def item655 : Nat → Nat := table64% "c0655.dat"

theorem checked655 : tested item655 1002281839680 := by
  constructor <;> decide +kernel

noncomputable def item656 : Nat → Nat := table64% "c0656.dat"

theorem checked656 : tested item656 1071825821312 := by
  constructor <;> decide +kernel

#print axioms checked656

end CollatzLocal.Frugal.Gain.Books.Archive
end
