module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item46 : Nat → Nat := table64% "c0046.dat"

theorem checked46 : tested item46 859200679632 := by
  constructor <;> decide +kernel

noncomputable def item47 : Nat → Nat := table64% "c0047.dat"

theorem checked47 : tested item47 2369883522496 := by
  constructor <;> decide +kernel

noncomputable def item49 : Nat → Nat := table64% "c0049.dat"

theorem checked49 : tested item49 1652035642208 := by
  constructor <;> decide +kernel

noncomputable def item50 : Nat → Nat := table64% "c0050.dat"

theorem checked50 : tested item50 648318757472 := by
  constructor <;> decide +kernel

noncomputable def item52 : Nat → Nat := table64% "c0052.dat"

theorem checked52 : tested item52 940415493360 := by
  constructor <;> decide +kernel

noncomputable def item53 : Nat → Nat := table64% "c0053.dat"

theorem checked53 : tested item53 1182856275008 := by
  constructor <;> decide +kernel

#print axioms checked53

end CollatzLocal.Frugal.Gain.Books.Archive
end
