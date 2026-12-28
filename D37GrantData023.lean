module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item208 : Nat → Nat := table64% "c0208.dat"

theorem checked208 : tested item208 1444010596192 := by
  constructor <;> decide +kernel

noncomputable def item209 : Nat → Nat := table64% "c0209.dat"

theorem checked209 : tested item209 2295688225728 := by
  constructor <;> decide +kernel

noncomputable def item211 : Nat → Nat := table64% "c0211.dat"

theorem checked211 : tested item211 2277064283968 := by
  constructor <;> decide +kernel

noncomputable def item212 : Nat → Nat := table64% "c0212.dat"

theorem checked212 : tested item212 563045645440 := by
  constructor <;> decide +kernel

noncomputable def item214 : Nat → Nat := table64% "c0214.dat"

theorem checked214 : tested item214 733972090864 := by
  constructor <;> decide +kernel

noncomputable def item215 : Nat → Nat := table64% "c0215.dat"

theorem checked215 : tested item215 3305062090112 := by
  constructor <;> decide +kernel

#print axioms checked215

end CollatzLocal.Frugal.Gain.Books.Archive
end
