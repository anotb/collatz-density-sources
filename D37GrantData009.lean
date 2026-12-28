module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item82 : Nat → Nat := table64% "c0082.dat"

theorem checked82 : tested item82 1583990652896 := by
  constructor <;> decide +kernel

noncomputable def item83 : Nat → Nat := table64% "c0083.dat"

theorem checked83 : tested item83 1775524770304 := by
  constructor <;> decide +kernel

noncomputable def item85 : Nat → Nat := table64% "c0085.dat"

theorem checked85 : tested item85 1365504204576 := by
  constructor <;> decide +kernel

noncomputable def item86 : Nat → Nat := table64% "c0086.dat"

theorem checked86 : tested item86 1043628244320 := by
  constructor <;> decide +kernel

noncomputable def item88 : Nat → Nat := table64% "c0088.dat"

theorem checked88 : tested item88 683253969136 := by
  constructor <;> decide +kernel

noncomputable def item89 : Nat → Nat := table64% "c0089.dat"

theorem checked89 : tested item89 1725207838336 := by
  constructor <;> decide +kernel

#print axioms checked89

end CollatzLocal.Frugal.Gain.Books.Archive
end
