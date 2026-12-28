module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item577 : Nat → Nat := table64% "c0577.dat"

theorem checked577 : tested item577 3714371085312 := by
  constructor <;> decide +kernel

noncomputable def item578 : Nat → Nat := table64% "c0578.dat"

theorem checked578 : tested item578 1237503204832 := by
  constructor <;> decide +kernel

noncomputable def item580 : Nat → Nat := table64% "c0580.dat"

theorem checked580 : tested item580 2989679888832 := by
  constructor <;> decide +kernel

noncomputable def item581 : Nat → Nat := table64% "c0581.dat"

theorem checked581 : tested item581 2751271919616 := by
  constructor <;> decide +kernel

noncomputable def item583 : Nat → Nat := table64% "c0583.dat"

theorem checked583 : tested item583 607268333008 := by
  constructor <;> decide +kernel

noncomputable def item584 : Nat → Nat := table64% "c0584.dat"

theorem checked584 : tested item584 1928455337120 := by
  constructor <;> decide +kernel

#print axioms checked584

end CollatzLocal.Frugal.Gain.Books.Archive
end
