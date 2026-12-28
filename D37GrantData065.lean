module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item586 : Nat → Nat := table64% "c0586.dat"

theorem checked586 : tested item586 874797624960 := by
  constructor <;> decide +kernel

noncomputable def item587 : Nat → Nat := table64% "c0587.dat"

theorem checked587 : tested item587 3361005719488 := by
  constructor <;> decide +kernel

noncomputable def item589 : Nat → Nat := table64% "c0589.dat"

theorem checked589 : tested item589 1989629825664 := by
  constructor <;> decide +kernel

noncomputable def item590 : Nat → Nat := table64% "c0590.dat"

theorem checked590 : tested item590 435156611448 := by
  constructor <;> decide +kernel

noncomputable def item592 : Nat → Nat := table64% "c0592.dat"

theorem checked592 : tested item592 3284395775936 := by
  constructor <;> decide +kernel

noncomputable def item593 : Nat → Nat := table64% "c0593.dat"

theorem checked593 : tested item593 11287467348736 := by
  constructor <;> decide +kernel

#print axioms checked593

end CollatzLocal.Frugal.Gain.Books.Archive
end
