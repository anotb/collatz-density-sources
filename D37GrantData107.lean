module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item964 : Nat → Nat := table64% "c0964.dat"

theorem checked964 : tested item964 777427168960 := by
  constructor <;> decide +kernel

noncomputable def item965 : Nat → Nat := table64% "c0965.dat"

theorem checked965 : tested item965 3397173826944 := by
  constructor <;> decide +kernel

noncomputable def item967 : Nat → Nat := table64% "c0967.dat"

theorem checked967 : tested item967 1937631349440 := by
  constructor <;> decide +kernel

noncomputable def item968 : Nat → Nat := table64% "c0968.dat"

theorem checked968 : tested item968 497619640848 := by
  constructor <;> decide +kernel

noncomputable def item970 : Nat → Nat := table64% "c0970.dat"

theorem checked970 : tested item970 1237047609152 := by
  constructor <;> decide +kernel

noncomputable def item971 : Nat → Nat := table64% "c0971.dat"

theorem checked971 : tested item971 11421939595904 := by
  constructor <;> decide +kernel

#print axioms checked971

end CollatzLocal.Frugal.Gain.Books.Archive
end
