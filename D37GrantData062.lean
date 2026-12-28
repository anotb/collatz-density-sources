module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item559 : Nat → Nat := table64% "c0559.dat"

theorem checked559 : tested item559 685980568224 := by
  constructor <;> decide +kernel

noncomputable def item560 : Nat → Nat := table64% "c0560.dat"

theorem checked560 : tested item560 1872459002688 := by
  constructor <;> decide +kernel

noncomputable def item562 : Nat → Nat := table64% "c0562.dat"

theorem checked562 : tested item562 3103316711424 := by
  constructor <;> decide +kernel

noncomputable def item563 : Nat → Nat := table64% "c0563.dat"

theorem checked563 : tested item563 474358046912 := by
  constructor <;> decide +kernel

noncomputable def item565 : Nat → Nat := table64% "c0565.dat"

theorem checked565 : tested item565 854965756864 := by
  constructor <;> decide +kernel

noncomputable def item566 : Nat → Nat := table64% "c0566.dat"

theorem checked566 : tested item566 5524879776512 := by
  constructor <;> decide +kernel

#print axioms checked566

end CollatzLocal.Frugal.Gain.Books.Archive
end
