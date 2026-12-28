module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item298 : Nat → Nat := table64% "c0298.dat"

theorem checked298 : tested item298 1018547527648 := by
  constructor <;> decide +kernel

noncomputable def item299 : Nat → Nat := table64% "c0299.dat"

theorem checked299 : tested item299 2500130578240 := by
  constructor <;> decide +kernel

noncomputable def item301 : Nat → Nat := table64% "c0301.dat"

theorem checked301 : tested item301 1250690050080 := by
  constructor <;> decide +kernel

noncomputable def item302 : Nat → Nat := table64% "c0302.dat"

theorem checked302 : tested item302 1484932235488 := by
  constructor <;> decide +kernel

noncomputable def item304 : Nat → Nat := table64% "c0304.dat"

theorem checked304 : tested item304 826845299680 := by
  constructor <;> decide +kernel

noncomputable def item305 : Nat → Nat := table64% "c0305.dat"

theorem checked305 : tested item305 1164004115104 := by
  constructor <;> decide +kernel

#print axioms checked305

end CollatzLocal.Frugal.Gain.Books.Archive
end
