module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item109 : Nat → Nat := table64% "c0109.dat"

theorem checked109 : tested item109 1472817419904 := by
  constructor <;> decide +kernel

noncomputable def item110 : Nat → Nat := table64% "c0110.dat"

theorem checked110 : tested item110 1230272531680 := by
  constructor <;> decide +kernel

noncomputable def item112 : Nat → Nat := table64% "c0112.dat"

theorem checked112 : tested item112 1807085499072 := by
  constructor <;> decide +kernel

noncomputable def item113 : Nat → Nat := table64% "c0113.dat"

theorem checked113 : tested item113 630237489856 := by
  constructor <;> decide +kernel

noncomputable def item115 : Nat → Nat := table64% "c0115.dat"

theorem checked115 : tested item115 957529473344 := by
  constructor <;> decide +kernel

noncomputable def item116 : Nat → Nat := table64% "c0116.dat"

theorem checked116 : tested item116 1159867953568 := by
  constructor <;> decide +kernel

#print axioms checked116

end CollatzLocal.Frugal.Gain.Books.Archive
end
