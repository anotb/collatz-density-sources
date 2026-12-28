module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item703 : Nat → Nat := table64% "c0703.dat"

theorem checked703 : tested item703 1367810495840 := by
  constructor <;> decide +kernel

noncomputable def item704 : Nat → Nat := table64% "c0704.dat"

theorem checked704 : tested item704 2434213059456 := by
  constructor <;> decide +kernel

noncomputable def item706 : Nat → Nat := table64% "c0706.dat"

theorem checked706 : tested item706 2714015512192 := by
  constructor <;> decide +kernel

noncomputable def item707 : Nat → Nat := table64% "c0707.dat"

theorem checked707 : tested item707 992337799680 := by
  constructor <;> decide +kernel

noncomputable def item709 : Nat → Nat := table64% "c0709.dat"

theorem checked709 : tested item709 1728241192896 := by
  constructor <;> decide +kernel

noncomputable def item710 : Nat → Nat := table64% "c0710.dat"

theorem checked710 : tested item710 1002391299712 := by
  constructor <;> decide +kernel

#print axioms checked710

end CollatzLocal.Frugal.Gain.Books.Archive
end
