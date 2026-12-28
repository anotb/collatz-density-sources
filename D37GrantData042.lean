module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item379 : Nat → Nat := table64% "c0379.dat"

theorem checked379 : tested item379 1470433600960 := by
  constructor <;> decide +kernel

noncomputable def item380 : Nat → Nat := table64% "c0380.dat"

theorem checked380 : tested item380 4471557128960 := by
  constructor <;> decide +kernel

noncomputable def item382 : Nat → Nat := table64% "c0382.dat"

theorem checked382 : tested item382 1274539338048 := by
  constructor <;> decide +kernel

noncomputable def item383 : Nat → Nat := table64% "c0383.dat"

theorem checked383 : tested item383 597515458368 := by
  constructor <;> decide +kernel

noncomputable def item385 : Nat → Nat := table64% "c0385.dat"

theorem checked385 : tested item385 751629926896 := by
  constructor <;> decide +kernel

noncomputable def item386 : Nat → Nat := table64% "c0386.dat"

theorem checked386 : tested item386 1661895727104 := by
  constructor <;> decide +kernel

#print axioms checked386

end CollatzLocal.Frugal.Gain.Books.Archive
end
