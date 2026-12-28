module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1009 : Nat → Nat := table64% "c1009.dat"

theorem checked1009 : tested item1009 1207473979328 := by
  constructor <;> decide +kernel

noncomputable def item1010 : Nat → Nat := table64% "c1010.dat"

theorem checked1010 : tested item1010 2646976924416 := by
  constructor <;> decide +kernel

noncomputable def item1012 : Nat → Nat := table64% "c1012.dat"

theorem checked1012 : tested item1012 2851769709696 := by
  constructor <;> decide +kernel

noncomputable def item1013 : Nat → Nat := table64% "c1013.dat"

theorem checked1013 : tested item1013 916037803696 := by
  constructor <;> decide +kernel

noncomputable def item1015 : Nat → Nat := table64% "c1015.dat"

theorem checked1015 : tested item1015 839963013792 := by
  constructor <;> decide +kernel

noncomputable def item1016 : Nat → Nat := table64% "c1016.dat"

theorem checked1016 : tested item1016 2461335862272 := by
  constructor <;> decide +kernel

#print axioms checked1016

end CollatzLocal.Frugal.Gain.Books.Archive
end
