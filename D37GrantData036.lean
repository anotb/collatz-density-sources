module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item325 : Nat → Nat := table64% "c0325.dat"

theorem checked325 : tested item325 3102752763648 := by
  constructor <;> decide +kernel

noncomputable def item326 : Nat → Nat := table64% "c0326.dat"

theorem checked326 : tested item326 1358959364704 := by
  constructor <;> decide +kernel

noncomputable def item328 : Nat → Nat := table64% "c0328.dat"

theorem checked328 : tested item328 981123593632 := by
  constructor <;> decide +kernel

noncomputable def item329 : Nat → Nat := table64% "c0329.dat"

theorem checked329 : tested item329 1767804608000 := by
  constructor <;> decide +kernel

noncomputable def item331 : Nat → Nat := table64% "c0331.dat"

theorem checked331 : tested item331 920050490816 := by
  constructor <;> decide +kernel

noncomputable def item332 : Nat → Nat := table64% "c0332.dat"

theorem checked332 : tested item332 1955888694464 := by
  constructor <;> decide +kernel

#print axioms checked332

end CollatzLocal.Frugal.Gain.Books.Archive
end
