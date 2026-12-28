module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item550 : Nat → Nat := table64% "c0550.dat"

theorem checked550 : tested item550 1479779807840 := by
  constructor <;> decide +kernel

noncomputable def item551 : Nat → Nat := table64% "c0551.dat"

theorem checked551 : tested item551 1299169216064 := by
  constructor <;> decide +kernel

noncomputable def item553 : Nat → Nat := table64% "c0553.dat"

theorem checked553 : tested item553 2541859016896 := by
  constructor <;> decide +kernel

noncomputable def item554 : Nat → Nat := table64% "c0554.dat"

theorem checked554 : tested item554 1234081734016 := by
  constructor <;> decide +kernel

noncomputable def item556 : Nat → Nat := table64% "c0556.dat"

theorem checked556 : tested item556 825963373232 := by
  constructor <;> decide +kernel

noncomputable def item557 : Nat → Nat := table64% "c0557.dat"

theorem checked557 : tested item557 4227744937152 := by
  constructor <;> decide +kernel

#print axioms checked557

end CollatzLocal.Frugal.Gain.Books.Archive
end
