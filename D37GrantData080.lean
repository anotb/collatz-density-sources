module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item721 : Nat → Nat := table64% "c0721.dat"

theorem checked721 : tested item721 745130910400 := by
  constructor <;> decide +kernel

noncomputable def item722 : Nat → Nat := table64% "c0722.dat"

theorem checked722 : tested item722 4564396973632 := by
  constructor <;> decide +kernel

noncomputable def item724 : Nat → Nat := table64% "c0724.dat"

theorem checked724 : tested item724 3115712632768 := by
  constructor <;> decide +kernel

noncomputable def item725 : Nat → Nat := table64% "c0725.dat"

theorem checked725 : tested item725 586102258912 := by
  constructor <;> decide +kernel

noncomputable def item727 : Nat → Nat := table64% "c0727.dat"

theorem checked727 : tested item727 1377678270560 := by
  constructor <;> decide +kernel

noncomputable def item728 : Nat → Nat := table64% "c0728.dat"

theorem checked728 : tested item728 6809490542208 := by
  constructor <;> decide +kernel

#print axioms checked728

end CollatzLocal.Frugal.Gain.Books.Archive
end
