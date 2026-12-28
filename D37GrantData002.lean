module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item19 : Nat → Nat := table64% "c0019.dat"

theorem checked19 : tested item19 1110972001024 := by
  constructor <;> decide +kernel

noncomputable def item20 : Nat → Nat := table64% "c0020.dat"

theorem checked20 : tested item20 3305992719360 := by
  constructor <;> decide +kernel

noncomputable def item22 : Nat → Nat := table64% "c0022.dat"

theorem checked22 : tested item22 2262162783168 := by
  constructor <;> decide +kernel

noncomputable def item23 : Nat → Nat := table64% "c0023.dat"

theorem checked23 : tested item23 459911902992 := by
  constructor <;> decide +kernel

noncomputable def item25 : Nat → Nat := table64% "c0025.dat"

theorem checked25 : tested item25 1192873073504 := by
  constructor <;> decide +kernel

noncomputable def item26 : Nat → Nat := table64% "c0026.dat"

theorem checked26 : tested item26 3134072164096 := by
  constructor <;> decide +kernel

#print axioms checked26

end CollatzLocal.Frugal.Gain.Books.Archive
end
