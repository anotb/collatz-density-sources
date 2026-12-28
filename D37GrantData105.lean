module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item946 : Nat → Nat := table64% "c0946.dat"

theorem checked946 : tested item946 837752285696 := by
  constructor <;> decide +kernel

noncomputable def item947 : Nat → Nat := table64% "c0947.dat"

theorem checked947 : tested item947 2864497676800 := by
  constructor <;> decide +kernel

noncomputable def item949 : Nat → Nat := table64% "c0949.dat"

theorem checked949 : tested item949 2031296098688 := by
  constructor <;> decide +kernel

noncomputable def item950 : Nat → Nat := table64% "c0950.dat"

theorem checked950 : tested item950 1042880811072 := by
  constructor <;> decide +kernel

noncomputable def item952 : Nat → Nat := table64% "c0952.dat"

theorem checked952 : tested item952 877465695696 := by
  constructor <;> decide +kernel

noncomputable def item953 : Nat → Nat := table64% "c0953.dat"

theorem checked953 : tested item953 1215203809344 := by
  constructor <;> decide +kernel

#print axioms checked953

end CollatzLocal.Frugal.Gain.Books.Archive
end
