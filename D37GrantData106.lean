module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item955 : Nat → Nat := table64% "c0955.dat"

theorem checked955 : tested item955 2139235336160 := by
  constructor <;> decide +kernel

noncomputable def item956 : Nat → Nat := table64% "c0956.dat"

theorem checked956 : tested item956 1900041314176 := by
  constructor <;> decide +kernel

noncomputable def item958 : Nat → Nat := table64% "c0958.dat"

theorem checked958 : tested item958 2389214650304 := by
  constructor <;> decide +kernel

noncomputable def item959 : Nat → Nat := table64% "c0959.dat"

theorem checked959 : tested item959 561786592256 := by
  constructor <;> decide +kernel

noncomputable def item961 : Nat → Nat := table64% "c0961.dat"

theorem checked961 : tested item961 761972683536 := by
  constructor <;> decide +kernel

noncomputable def item962 : Nat → Nat := table64% "c0962.dat"

theorem checked962 : tested item962 5365895723264 := by
  constructor <;> decide +kernel

#print axioms checked962

end CollatzLocal.Frugal.Gain.Books.Archive
end
