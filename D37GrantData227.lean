module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2044 : Nat → Nat := table64% "c2044.dat"

theorem checked2044 : tested item2044 1184803752512 := by
  constructor <;> decide +kernel

noncomputable def item2045 : Nat → Nat := table64% "c2045.dat"

theorem checked2045 : tested item2045 4141753037760 := by
  constructor <;> decide +kernel

noncomputable def item2047 : Nat → Nat := table64% "c2047.dat"

theorem checked2047 : tested item2047 3700700767616 := by
  constructor <;> decide +kernel

noncomputable def item2048 : Nat → Nat := table64% "c2048.dat"

theorem checked2048 : tested item2048 484096893856 := by
  constructor <;> decide +kernel

noncomputable def item2050 : Nat → Nat := table64% "c2050.dat"

theorem checked2050 : tested item2050 5094182562496 := by
  constructor <;> decide +kernel

noncomputable def item2051 : Nat → Nat := table64% "c2051.dat"

theorem checked2051 : tested item2051 17965742889472 := by
  constructor <;> decide +kernel

#print axioms checked2051

end CollatzLocal.Frugal.Gain.Books.Archive
end
