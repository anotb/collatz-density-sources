module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item748 : Nat → Nat := table64% "c0748.dat"

theorem checked748 : tested item748 1066600997568 := by
  constructor <;> decide +kernel

noncomputable def item749 : Nat → Nat := table64% "c0749.dat"

theorem checked749 : tested item749 3902958799040 := by
  constructor <;> decide +kernel

noncomputable def item751 : Nat → Nat := table64% "c0751.dat"

theorem checked751 : tested item751 1892090172352 := by
  constructor <;> decide +kernel

noncomputable def item752 : Nat → Nat := table64% "c0752.dat"

theorem checked752 : tested item752 487919805008 := by
  constructor <;> decide +kernel

noncomputable def item754 : Nat → Nat := table64% "c0754.dat"

theorem checked754 : tested item754 1304377372160 := by
  constructor <;> decide +kernel

noncomputable def item755 : Nat → Nat := table64% "c0755.dat"

theorem checked755 : tested item755 3474258336448 := by
  constructor <;> decide +kernel

#print axioms checked755

end CollatzLocal.Frugal.Gain.Books.Archive
end
