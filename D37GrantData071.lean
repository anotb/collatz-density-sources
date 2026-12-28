module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item640 : Nat → Nat := table64% "c0640.dat"

theorem checked640 : tested item640 1214683989312 := by
  constructor <;> decide +kernel

noncomputable def item641 : Nat → Nat := table64% "c0641.dat"

theorem checked641 : tested item641 3407862762432 := by
  constructor <;> decide +kernel

noncomputable def item643 : Nat → Nat := table64% "c0643.dat"

theorem checked643 : tested item643 1896289039136 := by
  constructor <;> decide +kernel

noncomputable def item644 : Nat → Nat := table64% "c0644.dat"

theorem checked644 : tested item644 600001393056 := by
  constructor <;> decide +kernel

noncomputable def item646 : Nat → Nat := table64% "c0646.dat"

theorem checked646 : tested item646 859352974368 := by
  constructor <;> decide +kernel

noncomputable def item647 : Nat → Nat := table64% "c0647.dat"

theorem checked647 : tested item647 5148953038976 := by
  constructor <;> decide +kernel

#print axioms checked647

end CollatzLocal.Frugal.Gain.Books.Archive
end
