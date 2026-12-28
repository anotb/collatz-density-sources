module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item388 : Nat → Nat := table64% "c0388.dat"

theorem checked388 : tested item388 1769346005472 := by
  constructor <;> decide +kernel

noncomputable def item389 : Nat → Nat := table64% "c0389.dat"

theorem checked389 : tested item389 1500748756800 := by
  constructor <;> decide +kernel

noncomputable def item391 : Nat → Nat := table64% "c0391.dat"

theorem checked391 : tested item391 2558821054656 := by
  constructor <;> decide +kernel

noncomputable def item392 : Nat → Nat := table64% "c0392.dat"

theorem checked392 : tested item392 805369275008 := by
  constructor <;> decide +kernel

noncomputable def item394 : Nat → Nat := table64% "c0394.dat"

theorem checked394 : tested item394 763848050704 := by
  constructor <;> decide +kernel

noncomputable def item395 : Nat → Nat := table64% "c0395.dat"

theorem checked395 : tested item395 10771905055488 := by
  constructor <;> decide +kernel

#print axioms checked395

end CollatzLocal.Frugal.Gain.Books.Archive
end
