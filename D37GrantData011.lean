module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item100 : Nat → Nat := table64% "c0100.dat"

theorem checked100 : tested item100 947836764688 := by
  constructor <;> decide +kernel

noncomputable def item101 : Nat → Nat := table64% "c0101.dat"

theorem checked101 : tested item101 3620264862208 := by
  constructor <;> decide +kernel

noncomputable def item103 : Nat → Nat := table64% "c0103.dat"

theorem checked103 : tested item103 5465251675328 := by
  constructor <;> decide +kernel

noncomputable def item104 : Nat → Nat := table64% "c0104.dat"

theorem checked104 : tested item104 740397402160 := by
  constructor <;> decide +kernel

noncomputable def item106 : Nat → Nat := table64% "c0106.dat"

theorem checked106 : tested item106 1581760162496 := by
  constructor <;> decide +kernel

noncomputable def item107 : Nat → Nat := table64% "c0107.dat"

theorem checked107 : tested item107 5676414986880 := by
  constructor <;> decide +kernel

#print axioms checked107

end CollatzLocal.Frugal.Gain.Books.Archive
end
