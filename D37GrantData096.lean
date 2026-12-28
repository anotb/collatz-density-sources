module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item865 : Nat → Nat := table64% "c0865.dat"

theorem checked865 : tested item865 962817527712 := by
  constructor <;> decide +kernel

noncomputable def item866 : Nat → Nat := table64% "c0866.dat"

theorem checked866 : tested item866 4791285876032 := by
  constructor <;> decide +kernel

noncomputable def item868 : Nat → Nat := table64% "c0868.dat"

theorem checked868 : tested item868 1152390721344 := by
  constructor <;> decide +kernel

noncomputable def item869 : Nat → Nat := table64% "c0869.dat"

theorem checked869 : tested item869 756910024880 := by
  constructor <;> decide +kernel

noncomputable def item871 : Nat → Nat := table64% "c0871.dat"

theorem checked871 : tested item871 1037204717840 := by
  constructor <;> decide +kernel

noncomputable def item872 : Nat → Nat := table64% "c0872.dat"

theorem checked872 : tested item872 3045887353920 := by
  constructor <;> decide +kernel

#print axioms checked872

end CollatzLocal.Frugal.Gain.Books.Archive
end
