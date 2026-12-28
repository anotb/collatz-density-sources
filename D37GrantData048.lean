module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item433 : Nat → Nat := table64% "c0433.dat"

theorem checked433 : tested item433 2616045714624 := by
  constructor <;> decide +kernel

noncomputable def item434 : Nat → Nat := table64% "c0434.dat"

theorem checked434 : tested item434 1289261961024 := by
  constructor <;> decide +kernel

noncomputable def item436 : Nat → Nat := table64% "c0436.dat"

theorem checked436 : tested item436 2059425226976 := by
  constructor <;> decide +kernel

noncomputable def item437 : Nat → Nat := table64% "c0437.dat"

theorem checked437 : tested item437 804739920256 := by
  constructor <;> decide +kernel

noncomputable def item439 : Nat → Nat := table64% "c0439.dat"

theorem checked439 : tested item439 1305663865376 := by
  constructor <;> decide +kernel

noncomputable def item440 : Nat → Nat := table64% "c0440.dat"

theorem checked440 : tested item440 1496296513696 := by
  constructor <;> decide +kernel

#print axioms checked440

end CollatzLocal.Frugal.Gain.Books.Archive
end
