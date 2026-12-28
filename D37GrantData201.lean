module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1810 : Nat → Nat := table64% "c1810.dat"

theorem checked1810 : tested item1810 1439709156064 := by
  constructor <;> decide +kernel

noncomputable def item1811 : Nat → Nat := table64% "c1811.dat"

theorem checked1811 : tested item1811 1780691479936 := by
  constructor <;> decide +kernel

noncomputable def item1813 : Nat → Nat := table64% "c1813.dat"

theorem checked1813 : tested item1813 1542438076928 := by
  constructor <;> decide +kernel

noncomputable def item1814 : Nat → Nat := table64% "c1814.dat"

theorem checked1814 : tested item1814 1368015615040 := by
  constructor <;> decide +kernel

noncomputable def item1816 : Nat → Nat := table64% "c1816.dat"

theorem checked1816 : tested item1816 943241499616 := by
  constructor <;> decide +kernel

noncomputable def item1817 : Nat → Nat := table64% "c1817.dat"

theorem checked1817 : tested item1817 914828036256 := by
  constructor <;> decide +kernel

#print axioms checked1817

end CollatzLocal.Frugal.Gain.Books.Archive
end
