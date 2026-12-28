module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item874 : Nat → Nat := table64% "c0874.dat"

theorem checked874 : tested item874 1672154198944 := by
  constructor <;> decide +kernel

noncomputable def item875 : Nat → Nat := table64% "c0875.dat"

theorem checked875 : tested item875 972747467328 := by
  constructor <;> decide +kernel

noncomputable def item877 : Nat → Nat := table64% "c0877.dat"

theorem checked877 : tested item877 3211869809280 := by
  constructor <;> decide +kernel

noncomputable def item878 : Nat → Nat := table64% "c0878.dat"

theorem checked878 : tested item878 812536625600 := by
  constructor <;> decide +kernel

noncomputable def item880 : Nat → Nat := table64% "c0880.dat"

theorem checked880 : tested item880 1887682225152 := by
  constructor <;> decide +kernel

noncomputable def item881 : Nat → Nat := table64% "c0881.dat"

theorem checked881 : tested item881 6712888130560 := by
  constructor <;> decide +kernel

#print axioms checked881

end CollatzLocal.Frugal.Gain.Books.Archive
end
