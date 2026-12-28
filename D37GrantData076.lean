module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item685 : Nat → Nat := table64% "c0685.dat"

theorem checked685 : tested item685 2195206489664 := by
  constructor <;> decide +kernel

noncomputable def item686 : Nat → Nat := table64% "c0686.dat"

theorem checked686 : tested item686 1464120543424 := by
  constructor <;> decide +kernel

noncomputable def item688 : Nat → Nat := table64% "c0688.dat"

theorem checked688 : tested item688 5386139985536 := by
  constructor <;> decide +kernel

noncomputable def item689 : Nat → Nat := table64% "c0689.dat"

theorem checked689 : tested item689 837745618000 := by
  constructor <;> decide +kernel

noncomputable def item691 : Nat → Nat := table64% "c0691.dat"

theorem checked691 : tested item691 1254570468960 := by
  constructor <;> decide +kernel

noncomputable def item692 : Nat → Nat := table64% "c0692.dat"

theorem checked692 : tested item692 3882020061632 := by
  constructor <;> decide +kernel

#print axioms checked692

end CollatzLocal.Frugal.Gain.Books.Archive
end
