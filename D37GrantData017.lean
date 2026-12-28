module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item154 : Nat → Nat := table64% "c0154.dat"

theorem checked154 : tested item154 1785151228608 := by
  constructor <;> decide +kernel

noncomputable def item155 : Nat → Nat := table64% "c0155.dat"

theorem checked155 : tested item155 5870044161664 := by
  constructor <;> decide +kernel

noncomputable def item157 : Nat → Nat := table64% "c0157.dat"

theorem checked157 : tested item157 2266604649216 := by
  constructor <;> decide +kernel

noncomputable def item158 : Nat → Nat := table64% "c0158.dat"

theorem checked158 : tested item158 507818423840 := by
  constructor <;> decide +kernel

noncomputable def item160 : Nat → Nat := table64% "c0160.dat"

theorem checked160 : tested item160 1195962634656 := by
  constructor <;> decide +kernel

noncomputable def item161 : Nat → Nat := table64% "c0161.dat"

theorem checked161 : tested item161 8594306934400 := by
  constructor <;> decide +kernel

#print axioms checked161

end CollatzLocal.Frugal.Gain.Books.Archive
end
