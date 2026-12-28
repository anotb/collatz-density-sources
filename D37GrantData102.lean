module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item919 : Nat → Nat := table64% "c0919.dat"

theorem checked919 : tested item919 3262302097024 := by
  constructor <;> decide +kernel

noncomputable def item920 : Nat → Nat := table64% "c0920.dat"

theorem checked920 : tested item920 1130780387424 := by
  constructor <;> decide +kernel

noncomputable def item922 : Nat → Nat := table64% "c0922.dat"

theorem checked922 : tested item922 1678798052320 := by
  constructor <;> decide +kernel

noncomputable def item923 : Nat → Nat := table64% "c0923.dat"

theorem checked923 : tested item923 736462088336 := by
  constructor <;> decide +kernel

noncomputable def item925 : Nat → Nat := table64% "c0925.dat"

theorem checked925 : tested item925 702633875488 := by
  constructor <;> decide +kernel

noncomputable def item926 : Nat → Nat := table64% "c0926.dat"

theorem checked926 : tested item926 1419476716864 := by
  constructor <;> decide +kernel

#print axioms checked926

end CollatzLocal.Frugal.Gain.Books.Archive
end
