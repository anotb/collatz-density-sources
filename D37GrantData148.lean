module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1333 : Nat → Nat := table64% "c1333.dat"

theorem checked1333 : tested item1333 5225378203200 := by
  constructor <;> decide +kernel

noncomputable def item1334 : Nat → Nat := table64% "c1334.dat"

theorem checked1334 : tested item1334 1899559204128 := by
  constructor <;> decide +kernel

noncomputable def item1336 : Nat → Nat := table64% "c1336.dat"

theorem checked1336 : tested item1336 5589851293952 := by
  constructor <;> decide +kernel

noncomputable def item1337 : Nat → Nat := table64% "c1337.dat"

theorem checked1337 : tested item1337 946098480304 := by
  constructor <;> decide +kernel

noncomputable def item1339 : Nat → Nat := table64% "c1339.dat"

theorem checked1339 : tested item1339 1031576871088 := by
  constructor <;> decide +kernel

noncomputable def item1340 : Nat → Nat := table64% "c1340.dat"

theorem checked1340 : tested item1340 3422905720512 := by
  constructor <;> decide +kernel

#print axioms checked1340

end CollatzLocal.Frugal.Gain.Books.Archive
end
