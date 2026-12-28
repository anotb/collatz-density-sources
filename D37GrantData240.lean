module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2161 : Nat → Nat := table64% "c2161.dat"

theorem checked2161 : tested item2161 907821068128 := by
  constructor <;> decide +kernel

noncomputable def item2162 : Nat → Nat := table64% "c2162.dat"

theorem checked2162 : tested item2162 3671765427200 := by
  constructor <;> decide +kernel

noncomputable def item2164 : Nat → Nat := table64% "c2164.dat"

theorem checked2164 : tested item2164 3504731842944 := by
  constructor <;> decide +kernel

noncomputable def item2165 : Nat → Nat := table64% "c2165.dat"

theorem checked2165 : tested item2165 1184924437728 := by
  constructor <;> decide +kernel

noncomputable def item2167 : Nat → Nat := table64% "c2167.dat"

theorem checked2167 : tested item2167 1002446290688 := by
  constructor <;> decide +kernel

noncomputable def item2168 : Nat → Nat := table64% "c2168.dat"

theorem checked2168 : tested item2168 1262990941312 := by
  constructor <;> decide +kernel

#print axioms checked2168

end CollatzLocal.Frugal.Gain.Books.Archive
end
