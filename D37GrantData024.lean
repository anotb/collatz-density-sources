module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item217 : Nat → Nat := table64% "c0217.dat"

theorem checked217 : tested item217 808179254880 := by
  constructor <;> decide +kernel

noncomputable def item218 : Nat → Nat := table64% "c0218.dat"

theorem checked218 : tested item218 2623999191936 := by
  constructor <;> decide +kernel

noncomputable def item220 : Nat → Nat := table64% "c0220.dat"

theorem checked220 : tested item220 2523121202240 := by
  constructor <;> decide +kernel

noncomputable def item221 : Nat → Nat := table64% "c0221.dat"

theorem checked221 : tested item221 1245758014880 := by
  constructor <;> decide +kernel

noncomputable def item223 : Nat → Nat := table64% "c0223.dat"

theorem checked223 : tested item223 743749400448 := by
  constructor <;> decide +kernel

noncomputable def item224 : Nat → Nat := table64% "c0224.dat"

theorem checked224 : tested item224 1166303127648 := by
  constructor <;> decide +kernel

#print axioms checked224

end CollatzLocal.Frugal.Gain.Books.Archive
end
