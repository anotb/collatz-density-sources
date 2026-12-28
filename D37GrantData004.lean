module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item37 : Nat → Nat := table64% "c0037.dat"

theorem checked37 : tested item37 1537791181120 := by
  constructor <;> decide +kernel

noncomputable def item38 : Nat → Nat := table64% "c0038.dat"

theorem checked38 : tested item38 1705724532736 := by
  constructor <;> decide +kernel

noncomputable def item40 : Nat → Nat := table64% "c0040.dat"

theorem checked40 : tested item40 3277399176768 := by
  constructor <;> decide +kernel

noncomputable def item41 : Nat → Nat := table64% "c0041.dat"

theorem checked41 : tested item41 926735021216 := by
  constructor <;> decide +kernel

noncomputable def item43 : Nat → Nat := table64% "c0043.dat"

theorem checked43 : tested item43 857184828560 := by
  constructor <;> decide +kernel

noncomputable def item44 : Nat → Nat := table64% "c0044.dat"

theorem checked44 : tested item44 3575322919232 := by
  constructor <;> decide +kernel

#print axioms checked44

end CollatzLocal.Frugal.Gain.Books.Archive
end
