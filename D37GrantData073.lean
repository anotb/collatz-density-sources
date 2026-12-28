module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item658 : Nat → Nat := table64% "c0658.dat"

theorem checked658 : tested item658 3388815338816 := by
  constructor <;> decide +kernel

noncomputable def item659 : Nat → Nat := table64% "c0659.dat"

theorem checked659 : tested item659 1649980388320 := by
  constructor <;> decide +kernel

noncomputable def item661 : Nat → Nat := table64% "c0661.dat"

theorem checked661 : tested item661 4822927710976 := by
  constructor <;> decide +kernel

noncomputable def item662 : Nat → Nat := table64% "c0662.dat"

theorem checked662 : tested item662 770387763280 := by
  constructor <;> decide +kernel

noncomputable def item664 : Nat → Nat := table64% "c0664.dat"

theorem checked664 : tested item664 908138981824 := by
  constructor <;> decide +kernel

noncomputable def item665 : Nat → Nat := table64% "c0665.dat"

theorem checked665 : tested item665 2506763759232 := by
  constructor <;> decide +kernel

#print axioms checked665

end CollatzLocal.Frugal.Gain.Books.Archive
end
