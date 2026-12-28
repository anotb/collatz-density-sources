module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item568 : Nat → Nat := table64% "c0568.dat"

theorem checked568 : tested item568 1237764515264 := by
  constructor <;> decide +kernel

noncomputable def item569 : Nat → Nat := table64% "c0569.dat"

theorem checked569 : tested item569 2363248208000 := by
  constructor <;> decide +kernel

noncomputable def item571 : Nat → Nat := table64% "c0571.dat"

theorem checked571 : tested item571 1092767944160 := by
  constructor <;> decide +kernel

noncomputable def item572 : Nat → Nat := table64% "c0572.dat"

theorem checked572 : tested item572 1106760840768 := by
  constructor <;> decide +kernel

noncomputable def item574 : Nat → Nat := table64% "c0574.dat"

theorem checked574 : tested item574 671915519632 := by
  constructor <;> decide +kernel

noncomputable def item575 : Nat → Nat := table64% "c0575.dat"

theorem checked575 : tested item575 1085223450368 := by
  constructor <;> decide +kernel

#print axioms checked575

end CollatzLocal.Frugal.Gain.Books.Archive
end
