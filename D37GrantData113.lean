module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1018 : Nat → Nat := table64% "c1018.dat"

theorem checked1018 : tested item1018 862732392688 := by
  constructor <;> decide +kernel

noncomputable def item1019 : Nat → Nat := table64% "c1019.dat"

theorem checked1019 : tested item1019 2100409716032 := by
  constructor <;> decide +kernel

noncomputable def item1021 : Nat → Nat := table64% "c1021.dat"

theorem checked1021 : tested item1021 1283920831424 := by
  constructor <;> decide +kernel

noncomputable def item1022 : Nat → Nat := table64% "c1022.dat"

theorem checked1022 : tested item1022 999407421712 := by
  constructor <;> decide +kernel

noncomputable def item1024 : Nat → Nat := table64% "c1024.dat"

theorem checked1024 : tested item1024 1204604347488 := by
  constructor <;> decide +kernel

noncomputable def item1025 : Nat → Nat := table64% "c1025.dat"

theorem checked1025 : tested item1025 1668175704544 := by
  constructor <;> decide +kernel

#print axioms checked1025

end CollatzLocal.Frugal.Gain.Books.Archive
end
