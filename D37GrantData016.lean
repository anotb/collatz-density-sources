module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item145 : Nat → Nat := table64% "c0145.dat"

theorem checked145 : tested item145 1876780386432 := by
  constructor <;> decide +kernel

noncomputable def item146 : Nat → Nat := table64% "c0146.dat"

theorem checked146 : tested item146 1118526844448 := by
  constructor <;> decide +kernel

noncomputable def item148 : Nat → Nat := table64% "c0148.dat"

theorem checked148 : tested item148 4135333605120 := by
  constructor <;> decide +kernel

noncomputable def item149 : Nat → Nat := table64% "c0149.dat"

theorem checked149 : tested item149 709391498704 := by
  constructor <;> decide +kernel

noncomputable def item151 : Nat → Nat := table64% "c0151.dat"

theorem checked151 : tested item151 1294296997568 := by
  constructor <;> decide +kernel

noncomputable def item152 : Nat → Nat := table64% "c0152.dat"

theorem checked152 : tested item152 5191652730368 := by
  constructor <;> decide +kernel

#print axioms checked152

end CollatzLocal.Frugal.Gain.Books.Archive
end
