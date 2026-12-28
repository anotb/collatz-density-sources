module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1864 : Nat → Nat := table64% "c1864.dat"

theorem checked1864 : tested item1864 1237699304992 := by
  constructor <;> decide +kernel

noncomputable def item1865 : Nat → Nat := table64% "c1865.dat"

theorem checked1865 : tested item1865 2707191441792 := by
  constructor <;> decide +kernel

noncomputable def item1867 : Nat → Nat := table64% "c1867.dat"

theorem checked1867 : tested item1867 2319143135744 := by
  constructor <;> decide +kernel

noncomputable def item1868 : Nat → Nat := table64% "c1868.dat"

theorem checked1868 : tested item1868 2377594869440 := by
  constructor <;> decide +kernel

noncomputable def item1870 : Nat → Nat := table64% "c1870.dat"

theorem checked1870 : tested item1870 1149964844576 := by
  constructor <;> decide +kernel

noncomputable def item1871 : Nat → Nat := table64% "c1871.dat"

theorem checked1871 : tested item1871 1179045031008 := by
  constructor <;> decide +kernel

#print axioms checked1871

end CollatzLocal.Frugal.Gain.Books.Archive
end
