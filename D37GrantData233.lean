module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2098 : Nat → Nat := table64% "c2098.dat"

theorem checked2098 : tested item2098 1073135409696 := by
  constructor <;> decide +kernel

noncomputable def item2099 : Nat → Nat := table64% "c2099.dat"

theorem checked2099 : tested item2099 4016041336512 := by
  constructor <;> decide +kernel

noncomputable def item2101 : Nat → Nat := table64% "c2101.dat"

theorem checked2101 : tested item2101 2445454091776 := by
  constructor <;> decide +kernel

noncomputable def item2102 : Nat → Nat := table64% "c2102.dat"

theorem checked2102 : tested item2102 602828631984 := by
  constructor <;> decide +kernel

noncomputable def item2104 : Nat → Nat := table64% "c2104.dat"

theorem checked2104 : tested item2104 794180936848 := by
  constructor <;> decide +kernel

noncomputable def item2105 : Nat → Nat := table64% "c2105.dat"

theorem checked2105 : tested item2105 11121681440256 := by
  constructor <;> decide +kernel

#print axioms checked2105

end CollatzLocal.Frugal.Gain.Books.Archive
end
