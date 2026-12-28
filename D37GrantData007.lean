module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item64 : Nat → Nat := table64% "c0064.dat"

theorem checked64 : tested item64 1313519916800 := by
  constructor <;> decide +kernel

noncomputable def item65 : Nat → Nat := table64% "c0065.dat"

theorem checked65 : tested item65 1379550793728 := by
  constructor <;> decide +kernel

noncomputable def item67 : Nat → Nat := table64% "c0067.dat"

theorem checked67 : tested item67 2826865438272 := by
  constructor <;> decide +kernel

noncomputable def item68 : Nat → Nat := table64% "c0068.dat"

theorem checked68 : tested item68 1820090709152 := by
  constructor <;> decide +kernel

noncomputable def item70 : Nat → Nat := table64% "c0070.dat"

theorem checked70 : tested item70 747152267376 := by
  constructor <;> decide +kernel

noncomputable def item71 : Nat → Nat := table64% "c0071.dat"

theorem checked71 : tested item71 3615292749504 := by
  constructor <;> decide +kernel

#print axioms checked71

end CollatzLocal.Frugal.Gain.Books.Archive
end
