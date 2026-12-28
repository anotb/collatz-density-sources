module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item172 : Nat → Nat := table64% "c0172.dat"

theorem checked172 : tested item172 2057210679744 := by
  constructor <;> decide +kernel

noncomputable def item173 : Nat → Nat := table64% "c0173.dat"

theorem checked173 : tested item173 1338581466240 := by
  constructor <;> decide +kernel

noncomputable def item175 : Nat → Nat := table64% "c0175.dat"

theorem checked175 : tested item175 4551529896576 := by
  constructor <;> decide +kernel

noncomputable def item176 : Nat → Nat := table64% "c0176.dat"

theorem checked176 : tested item176 746132183472 := by
  constructor <;> decide +kernel

noncomputable def item178 : Nat → Nat := table64% "c0178.dat"

theorem checked178 : tested item178 879169208544 := by
  constructor <;> decide +kernel

noncomputable def item179 : Nat → Nat := table64% "c0179.dat"

theorem checked179 : tested item179 1825551823648 := by
  constructor <;> decide +kernel

#print axioms checked179

end CollatzLocal.Frugal.Gain.Books.Archive
end
