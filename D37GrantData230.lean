module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2071 : Nat → Nat := table64% "c2071.dat"

theorem checked2071 : tested item2071 632580101664 := by
  constructor <;> decide +kernel

noncomputable def item2072 : Nat → Nat := table64% "c2072.dat"

theorem checked2072 : tested item2072 2503282573696 := by
  constructor <;> decide +kernel

noncomputable def item2074 : Nat → Nat := table64% "c2074.dat"

theorem checked2074 : tested item2074 1259520791712 := by
  constructor <;> decide +kernel

noncomputable def item2075 : Nat → Nat := table64% "c2075.dat"

theorem checked2075 : tested item2075 1194198175200 := by
  constructor <;> decide +kernel

noncomputable def item2077 : Nat → Nat := table64% "c2077.dat"

theorem checked2077 : tested item2077 881308524960 := by
  constructor <;> decide +kernel

noncomputable def item2078 : Nat → Nat := table64% "c2078.dat"

theorem checked2078 : tested item2078 1820162142784 := by
  constructor <;> decide +kernel

#print axioms checked2078

end CollatzLocal.Frugal.Gain.Books.Archive
end
