module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item442 : Nat → Nat := table64% "c0442.dat"

theorem checked442 : tested item442 2281021057888 := by
  constructor <;> decide +kernel

noncomputable def item443 : Nat → Nat := table64% "c0443.dat"

theorem checked443 : tested item443 1471296138656 := by
  constructor <;> decide +kernel

noncomputable def item445 : Nat → Nat := table64% "c0445.dat"

theorem checked445 : tested item445 10152288905984 := by
  constructor <;> decide +kernel

noncomputable def item446 : Nat → Nat := table64% "c0446.dat"

theorem checked446 : tested item446 532497280640 := by
  constructor <;> decide +kernel

noncomputable def item448 : Nat → Nat := table64% "c0448.dat"

theorem checked448 : tested item448 1112420950144 := by
  constructor <;> decide +kernel

noncomputable def item449 : Nat → Nat := table64% "c0449.dat"

theorem checked449 : tested item449 4674815292416 := by
  constructor <;> decide +kernel

#print axioms checked449

end CollatzLocal.Frugal.Gain.Books.Archive
end
