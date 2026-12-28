module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item757 : Nat → Nat := table64% "c0757.dat"

theorem checked757 : tested item757 1190478964192 := by
  constructor <;> decide +kernel

noncomputable def item758 : Nat → Nat := table64% "c0758.dat"

theorem checked758 : tested item758 2295471205088 := by
  constructor <;> decide +kernel

noncomputable def item760 : Nat → Nat := table64% "c0760.dat"

theorem checked760 : tested item760 1621980341280 := by
  constructor <;> decide +kernel

noncomputable def item761 : Nat → Nat := table64% "c0761.dat"

theorem checked761 : tested item761 635247163872 := by
  constructor <;> decide +kernel

noncomputable def item763 : Nat → Nat := table64% "c0763.dat"

theorem checked763 : tested item763 1451032636928 := by
  constructor <;> decide +kernel

noncomputable def item764 : Nat → Nat := table64% "c0764.dat"

theorem checked764 : tested item764 723362621872 := by
  constructor <;> decide +kernel

#print axioms checked764

end CollatzLocal.Frugal.Gain.Books.Archive
end
