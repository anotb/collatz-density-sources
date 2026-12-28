module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1936 : Nat → Nat := table64% "c1936.dat"

theorem checked1936 : tested item1936 880770937008 := by
  constructor <;> decide +kernel

noncomputable def item1937 : Nat → Nat := table64% "c1937.dat"

theorem checked1937 : tested item1937 6605941587712 := by
  constructor <;> decide +kernel

noncomputable def item1939 : Nat → Nat := table64% "c1939.dat"

theorem checked1939 : tested item1939 2403635337088 := by
  constructor <;> decide +kernel

noncomputable def item1940 : Nat → Nat := table64% "c1940.dat"

theorem checked1940 : tested item1940 614822059328 := by
  constructor <;> decide +kernel

noncomputable def item1942 : Nat → Nat := table64% "c1942.dat"

theorem checked1942 : tested item1942 1624943669312 := by
  constructor <;> decide +kernel

noncomputable def item1943 : Nat → Nat := table64% "c1943.dat"

theorem checked1943 : tested item1943 5911005294848 := by
  constructor <;> decide +kernel

#print axioms checked1943

end CollatzLocal.Frugal.Gain.Books.Archive
end
