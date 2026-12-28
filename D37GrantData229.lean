module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2062 : Nat → Nat := table64% "c2062.dat"

theorem checked2062 : tested item2062 3599708071232 := by
  constructor <;> decide +kernel

noncomputable def item2063 : Nat → Nat := table64% "c2063.dat"

theorem checked2063 : tested item2063 1381653297056 := by
  constructor <;> decide +kernel

noncomputable def item2065 : Nat → Nat := table64% "c2065.dat"

theorem checked2065 : tested item2065 5205636004864 := by
  constructor <;> decide +kernel

noncomputable def item2066 : Nat → Nat := table64% "c2066.dat"

theorem checked2066 : tested item2066 706115973584 := by
  constructor <;> decide +kernel

noncomputable def item2068 : Nat → Nat := table64% "c2068.dat"

theorem checked2068 : tested item2068 1148596529632 := by
  constructor <;> decide +kernel

noncomputable def item2069 : Nat → Nat := table64% "c2069.dat"

theorem checked2069 : tested item2069 5754421434624 := by
  constructor <;> decide +kernel

#print axioms checked2069

end CollatzLocal.Frugal.Gain.Books.Archive
end
