module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1 : Nat → Nat := table64% "c0001.dat"

theorem checked1 : tested item1 1391970309280 := by
  constructor <;> decide +kernel

noncomputable def item2 : Nat → Nat := table64% "c0002.dat"

theorem checked2 : tested item2 2304423659840 := by
  constructor <;> decide +kernel

noncomputable def item4 : Nat → Nat := table64% "c0004.dat"

theorem checked4 : tested item4 1342063709312 := by
  constructor <;> decide +kernel

noncomputable def item5 : Nat → Nat := table64% "c0005.dat"

theorem checked5 : tested item5 930506038768 := by
  constructor <;> decide +kernel

noncomputable def item7 : Nat → Nat := table64% "c0007.dat"

theorem checked7 : tested item7 756990698016 := by
  constructor <;> decide +kernel

noncomputable def item8 : Nat → Nat := table64% "c0008.dat"

theorem checked8 : tested item8 1527132860096 := by
  constructor <;> decide +kernel

#print axioms checked8

end CollatzLocal.Frugal.Gain.Books.Archive
end
