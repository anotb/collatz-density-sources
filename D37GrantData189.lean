module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1702 : Nat → Nat := table64% "c1702.dat"

theorem checked1702 : tested item1702 1861399911648 := by
  constructor <;> decide +kernel

noncomputable def item1703 : Nat → Nat := table64% "c1703.dat"

theorem checked1703 : tested item1703 2096628393216 := by
  constructor <;> decide +kernel

noncomputable def item1705 : Nat → Nat := table64% "c1705.dat"

theorem checked1705 : tested item1705 1434867854368 := by
  constructor <;> decide +kernel

noncomputable def item1706 : Nat → Nat := table64% "c1706.dat"

theorem checked1706 : tested item1706 1849648110080 := by
  constructor <;> decide +kernel

noncomputable def item1708 : Nat → Nat := table64% "c1708.dat"

theorem checked1708 : tested item1708 1100152922752 := by
  constructor <;> decide +kernel

noncomputable def item1709 : Nat → Nat := table64% "c1709.dat"

theorem checked1709 : tested item1709 5015014320320 := by
  constructor <;> decide +kernel

#print axioms checked1709

end CollatzLocal.Frugal.Gain.Books.Archive
end
