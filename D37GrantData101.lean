module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item910 : Nat → Nat := table64% "c0910.dat"

theorem checked910 : tested item910 1743432836384 := by
  constructor <;> decide +kernel

noncomputable def item911 : Nat → Nat := table64% "c0911.dat"

theorem checked911 : tested item911 8432636070784 := by
  constructor <;> decide +kernel

noncomputable def item913 : Nat → Nat := table64% "c0913.dat"

theorem checked913 : tested item913 2876018940032 := by
  constructor <;> decide +kernel

noncomputable def item914 : Nat → Nat := table64% "c0914.dat"

theorem checked914 : tested item914 516695893904 := by
  constructor <;> decide +kernel

noncomputable def item916 : Nat → Nat := table64% "c0916.dat"

theorem checked916 : tested item916 1224514135808 := by
  constructor <;> decide +kernel

noncomputable def item917 : Nat → Nat := table64% "c0917.dat"

theorem checked917 : tested item917 6413369663104 := by
  constructor <;> decide +kernel

#print axioms checked917

end CollatzLocal.Frugal.Gain.Books.Archive
end
