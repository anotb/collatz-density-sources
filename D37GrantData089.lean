module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item802 : Nat → Nat := table64% "c0802.dat"

theorem checked802 : tested item802 856543279072 := by
  constructor <;> decide +kernel

noncomputable def item803 : Nat → Nat := table64% "c0803.dat"

theorem checked803 : tested item803 2227828091200 := by
  constructor <;> decide +kernel

noncomputable def item805 : Nat → Nat := table64% "c0805.dat"

theorem checked805 : tested item805 3232099540608 := by
  constructor <;> decide +kernel

noncomputable def item806 : Nat → Nat := table64% "c0806.dat"

theorem checked806 : tested item806 557292062128 := by
  constructor <;> decide +kernel

noncomputable def item808 : Nat → Nat := table64% "c0808.dat"

theorem checked808 : tested item808 684793065424 := by
  constructor <;> decide +kernel

noncomputable def item809 : Nat → Nat := table64% "c0809.dat"

theorem checked809 : tested item809 2124073193184 := by
  constructor <;> decide +kernel

#print axioms checked809

end CollatzLocal.Frugal.Gain.Books.Archive
end
