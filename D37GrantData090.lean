module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item811 : Nat → Nat := table64% "c0811.dat"

theorem checked811 : tested item811 1529561332672 := by
  constructor <;> decide +kernel

noncomputable def item812 : Nat → Nat := table64% "c0812.dat"

theorem checked812 : tested item812 1758939019552 := by
  constructor <;> decide +kernel

noncomputable def item814 : Nat → Nat := table64% "c0814.dat"

theorem checked814 : tested item814 1566996439520 := by
  constructor <;> decide +kernel

noncomputable def item815 : Nat → Nat := table64% "c0815.dat"

theorem checked815 : tested item815 1361275743616 := by
  constructor <;> decide +kernel

noncomputable def item817 : Nat → Nat := table64% "c0817.dat"

theorem checked817 : tested item817 855662153184 := by
  constructor <;> decide +kernel

noncomputable def item818 : Nat → Nat := table64% "c0818.dat"

theorem checked818 : tested item818 2218980103840 := by
  constructor <;> decide +kernel

#print axioms checked818

end CollatzLocal.Frugal.Gain.Books.Archive
end
