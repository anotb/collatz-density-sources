module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item766 : Nat → Nat := table64% "c0766.dat"

theorem checked766 : tested item766 1170196872032 := by
  constructor <;> decide +kernel

noncomputable def item767 : Nat → Nat := table64% "c0767.dat"

theorem checked767 : tested item767 2185740938080 := by
  constructor <;> decide +kernel

noncomputable def item769 : Nat → Nat := table64% "c0769.dat"

theorem checked769 : tested item769 6291225686272 := by
  constructor <;> decide +kernel

noncomputable def item770 : Nat → Nat := table64% "c0770.dat"

theorem checked770 : tested item770 996092165024 := by
  constructor <;> decide +kernel

noncomputable def item772 : Nat → Nat := table64% "c0772.dat"

theorem checked772 : tested item772 839231621808 := by
  constructor <;> decide +kernel

noncomputable def item773 : Nat → Nat := table64% "c0773.dat"

theorem checked773 : tested item773 2084434276800 := by
  constructor <;> decide +kernel

#print axioms checked773

end CollatzLocal.Frugal.Gain.Books.Archive
end
