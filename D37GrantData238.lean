module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2143 : Nat → Nat := table64% "c2143.dat"

theorem checked2143 : tested item2143 2425335335936 := by
  constructor <;> decide +kernel

noncomputable def item2144 : Nat → Nat := table64% "c2144.dat"

theorem checked2144 : tested item2144 1270708656128 := by
  constructor <;> decide +kernel

noncomputable def item2146 : Nat → Nat := table64% "c2146.dat"

theorem checked2146 : tested item2146 6509906659328 := by
  constructor <;> decide +kernel

noncomputable def item2147 : Nat → Nat := table64% "c2147.dat"

theorem checked2147 : tested item2147 772797623344 := by
  constructor <;> decide +kernel

noncomputable def item2149 : Nat → Nat := table64% "c2149.dat"

theorem checked2149 : tested item2149 1184653381248 := by
  constructor <;> decide +kernel

noncomputable def item2150 : Nat → Nat := table64% "c2150.dat"

theorem checked2150 : tested item2150 4293637695040 := by
  constructor <;> decide +kernel

#print axioms checked2150

end CollatzLocal.Frugal.Gain.Books.Archive
end
