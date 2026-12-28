module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item892 : Nat → Nat := table64% "c0892.dat"

theorem checked892 : tested item892 1116004359488 := by
  constructor <;> decide +kernel

noncomputable def item893 : Nat → Nat := table64% "c0893.dat"

theorem checked893 : tested item893 2147832509376 := by
  constructor <;> decide +kernel

noncomputable def item895 : Nat → Nat := table64% "c0895.dat"

theorem checked895 : tested item895 1127469642560 := by
  constructor <;> decide +kernel

noncomputable def item896 : Nat → Nat := table64% "c0896.dat"

theorem checked896 : tested item896 1507902996480 := by
  constructor <;> decide +kernel

noncomputable def item898 : Nat → Nat := table64% "c0898.dat"

theorem checked898 : tested item898 986373226240 := by
  constructor <;> decide +kernel

noncomputable def item899 : Nat → Nat := table64% "c0899.dat"

theorem checked899 : tested item899 1133480517248 := by
  constructor <;> decide +kernel

#print axioms checked899

end CollatzLocal.Frugal.Gain.Books.Archive
end
