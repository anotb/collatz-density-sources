module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item667 : Nat → Nat := table64% "c0667.dat"

theorem checked667 : tested item667 1051599600288 := by
  constructor <;> decide +kernel

noncomputable def item668 : Nat → Nat := table64% "c0668.dat"

theorem checked668 : tested item668 10735775337856 := by
  constructor <;> decide +kernel

noncomputable def item670 : Nat → Nat := table64% "c0670.dat"

theorem checked670 : tested item670 2258688326144 := by
  constructor <;> decide +kernel

noncomputable def item671 : Nat → Nat := table64% "c0671.dat"

theorem checked671 : tested item671 417419014592 := by
  constructor <;> decide +kernel

noncomputable def item673 : Nat → Nat := table64% "c0673.dat"

theorem checked673 : tested item673 2136950220032 := by
  constructor <;> decide +kernel

noncomputable def item674 : Nat → Nat := table64% "c0674.dat"

theorem checked674 : tested item674 6730222987776 := by
  constructor <;> decide +kernel

#print axioms checked674

end CollatzLocal.Frugal.Gain.Books.Archive
end
