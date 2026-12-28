module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item982 : Nat → Nat := table64% "c0982.dat"

theorem checked982 : tested item982 2243411247808 := by
  constructor <;> decide +kernel

noncomputable def item983 : Nat → Nat := table64% "c0983.dat"

theorem checked983 : tested item983 1946565129824 := by
  constructor <;> decide +kernel

noncomputable def item985 : Nat → Nat := table64% "c0985.dat"

theorem checked985 : tested item985 1888988444256 := by
  constructor <;> decide +kernel

noncomputable def item986 : Nat → Nat := table64% "c0986.dat"

theorem checked986 : tested item986 1126269453104 := by
  constructor <;> decide +kernel

noncomputable def item988 : Nat → Nat := table64% "c0988.dat"

theorem checked988 : tested item988 891276897152 := by
  constructor <;> decide +kernel

noncomputable def item989 : Nat → Nat := table64% "c0989.dat"

theorem checked989 : tested item989 2393271691776 := by
  constructor <;> decide +kernel

#print axioms checked989

end CollatzLocal.Frugal.Gain.Books.Archive
end
