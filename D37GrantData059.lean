module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item532 : Nat → Nat := table64% "c0532.dat"

theorem checked532 : tested item532 1111337104400 := by
  constructor <;> decide +kernel

noncomputable def item533 : Nat → Nat := table64% "c0533.dat"

theorem checked533 : tested item533 2447945414976 := by
  constructor <;> decide +kernel

noncomputable def item535 : Nat → Nat := table64% "c0535.dat"

theorem checked535 : tested item535 1291315664832 := by
  constructor <;> decide +kernel

noncomputable def item536 : Nat → Nat := table64% "c0536.dat"

theorem checked536 : tested item536 644532686160 := by
  constructor <;> decide +kernel

noncomputable def item538 : Nat → Nat := table64% "c0538.dat"

theorem checked538 : tested item538 1825156394272 := by
  constructor <;> decide +kernel

noncomputable def item539 : Nat → Nat := table64% "c0539.dat"

theorem checked539 : tested item539 1423546602048 := by
  constructor <;> decide +kernel

#print axioms checked539

end CollatzLocal.Frugal.Gain.Books.Archive
end
