module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item406 : Nat → Nat := table64% "c0406.dat"

theorem checked406 : tested item406 1387919335456 := by
  constructor <;> decide +kernel

noncomputable def item407 : Nat → Nat := table64% "c0407.dat"

theorem checked407 : tested item407 3725698936832 := by
  constructor <;> decide +kernel

noncomputable def item409 : Nat → Nat := table64% "c0409.dat"

theorem checked409 : tested item409 2090403589888 := by
  constructor <;> decide +kernel

noncomputable def item410 : Nat → Nat := table64% "c0410.dat"

theorem checked410 : tested item410 4873779496320 := by
  constructor <;> decide +kernel

noncomputable def item412 : Nat → Nat := table64% "c0412.dat"

theorem checked412 : tested item412 775731797536 := by
  constructor <;> decide +kernel

noncomputable def item413 : Nat → Nat := table64% "c0413.dat"

theorem checked413 : tested item413 1321111260544 := by
  constructor <;> decide +kernel

#print axioms checked413

end CollatzLocal.Frugal.Gain.Books.Archive
end
