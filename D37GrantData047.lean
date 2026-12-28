module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item424 : Nat → Nat := table64% "c0424.dat"

theorem checked424 : tested item424 778046820272 := by
  constructor <;> decide +kernel

noncomputable def item425 : Nat → Nat := table64% "c0425.dat"

theorem checked425 : tested item425 5292060550016 := by
  constructor <;> decide +kernel

noncomputable def item427 : Nat → Nat := table64% "c0427.dat"

theorem checked427 : tested item427 2929508590720 := by
  constructor <;> decide +kernel

noncomputable def item428 : Nat → Nat := table64% "c0428.dat"

theorem checked428 : tested item428 471759922208 := by
  constructor <;> decide +kernel

noncomputable def item430 : Nat → Nat := table64% "c0430.dat"

theorem checked430 : tested item430 1872592114304 := by
  constructor <;> decide +kernel

noncomputable def item431 : Nat → Nat := table64% "c0431.dat"

theorem checked431 : tested item431 3146713220544 := by
  constructor <;> decide +kernel

#print axioms checked431

end CollatzLocal.Frugal.Gain.Books.Archive
end
