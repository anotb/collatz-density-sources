module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item127 : Nat → Nat := table64% "c0127.dat"

theorem checked127 : tested item127 802272803520 := by
  constructor <;> decide +kernel

noncomputable def item128 : Nat → Nat := table64% "c0128.dat"

theorem checked128 : tested item128 2093941930560 := by
  constructor <;> decide +kernel

noncomputable def item130 : Nat → Nat := table64% "c0130.dat"

theorem checked130 : tested item130 1288449178880 := by
  constructor <;> decide +kernel

noncomputable def item131 : Nat → Nat := table64% "c0131.dat"

theorem checked131 : tested item131 1091167553760 := by
  constructor <;> decide +kernel

noncomputable def item133 : Nat → Nat := table64% "c0133.dat"

theorem checked133 : tested item133 933958837152 := by
  constructor <;> decide +kernel

noncomputable def item134 : Nat → Nat := table64% "c0134.dat"

theorem checked134 : tested item134 3450028951168 := by
  constructor <;> decide +kernel

#print axioms checked134

end CollatzLocal.Frugal.Gain.Books.Archive
end
