module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item190 : Nat → Nat := table64% "c0190.dat"

theorem checked190 : tested item190 2380861045568 := by
  constructor <;> decide +kernel

noncomputable def item191 : Nat → Nat := table64% "c0191.dat"

theorem checked191 : tested item191 1453050786304 := by
  constructor <;> decide +kernel

noncomputable def item193 : Nat → Nat := table64% "c0193.dat"

theorem checked193 : tested item193 1309040705568 := by
  constructor <;> decide +kernel

noncomputable def item194 : Nat → Nat := table64% "c0194.dat"

theorem checked194 : tested item194 791335731200 := by
  constructor <;> decide +kernel

noncomputable def item196 : Nat → Nat := table64% "c0196.dat"

theorem checked196 : tested item196 815777967280 := by
  constructor <;> decide +kernel

noncomputable def item197 : Nat → Nat := table64% "c0197.dat"

theorem checked197 : tested item197 1778437640448 := by
  constructor <;> decide +kernel

#print axioms checked197

end CollatzLocal.Frugal.Gain.Books.Archive
end
