module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1792 : Nat → Nat := table64% "c1792.dat"

theorem checked1792 : tested item1792 2723213595584 := by
  constructor <;> decide +kernel

noncomputable def item1793 : Nat → Nat := table64% "c1793.dat"

theorem checked1793 : tested item1793 1542663821376 := by
  constructor <;> decide +kernel

noncomputable def item1795 : Nat → Nat := table64% "c1795.dat"

theorem checked1795 : tested item1795 5869377654144 := by
  constructor <;> decide +kernel

noncomputable def item1796 : Nat → Nat := table64% "c1796.dat"

theorem checked1796 : tested item1796 921781034256 := by
  constructor <;> decide +kernel

noncomputable def item1798 : Nat → Nat := table64% "c1798.dat"

theorem checked1798 : tested item1798 731714700128 := by
  constructor <;> decide +kernel

noncomputable def item1799 : Nat → Nat := table64% "c1799.dat"

theorem checked1799 : tested item1799 2409640504320 := by
  constructor <;> decide +kernel

#print axioms checked1799

end CollatzLocal.Frugal.Gain.Books.Archive
end
