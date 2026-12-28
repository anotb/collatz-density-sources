module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item820 : Nat → Nat := table64% "c0820.dat"

theorem checked820 : tested item820 9392632927872 := by
  constructor <;> decide +kernel

noncomputable def item821 : Nat → Nat := table64% "c0821.dat"

theorem checked821 : tested item821 1541002270304 := by
  constructor <;> decide +kernel

noncomputable def item823 : Nat → Nat := table64% "c0823.dat"

theorem checked823 : tested item823 3678472020288 := by
  constructor <;> decide +kernel

noncomputable def item824 : Nat → Nat := table64% "c0824.dat"

theorem checked824 : tested item824 1006259848624 := by
  constructor <;> decide +kernel

noncomputable def item826 : Nat → Nat := table64% "c0826.dat"

theorem checked826 : tested item826 610929759232 := by
  constructor <;> decide +kernel

noncomputable def item827 : Nat → Nat := table64% "c0827.dat"

theorem checked827 : tested item827 2486445612480 := by
  constructor <;> decide +kernel

#print axioms checked827

end CollatzLocal.Frugal.Gain.Books.Archive
end
