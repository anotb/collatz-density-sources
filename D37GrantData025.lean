module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item226 : Nat → Nat := table64% "c0226.dat"

theorem checked226 : tested item226 1243817924096 := by
  constructor <;> decide +kernel

noncomputable def item227 : Nat → Nat := table64% "c0227.dat"

theorem checked227 : tested item227 2218175389408 := by
  constructor <;> decide +kernel

noncomputable def item229 : Nat → Nat := table64% "c0229.dat"

theorem checked229 : tested item229 2563830841920 := by
  constructor <;> decide +kernel

noncomputable def item230 : Nat → Nat := table64% "c0230.dat"

theorem checked230 : tested item230 576289906560 := by
  constructor <;> decide +kernel

noncomputable def item232 : Nat → Nat := table64% "c0232.dat"

theorem checked232 : tested item232 617925258208 := by
  constructor <;> decide +kernel

noncomputable def item233 : Nat → Nat := table64% "c0233.dat"

theorem checked233 : tested item233 6534921872768 := by
  constructor <;> decide +kernel

#print axioms checked233

end CollatzLocal.Frugal.Gain.Books.Archive
end
