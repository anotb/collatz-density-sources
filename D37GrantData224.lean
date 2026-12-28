module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2017 : Nat → Nat := table64% "c2017.dat"

theorem checked2017 : tested item2017 787062187104 := by
  constructor <;> decide +kernel

noncomputable def item2018 : Nat → Nat := table64% "c2018.dat"

theorem checked2018 : tested item2018 2013238701248 := by
  constructor <;> decide +kernel

noncomputable def item2020 : Nat → Nat := table64% "c2020.dat"

theorem checked2020 : tested item2020 4354082512640 := by
  constructor <;> decide +kernel

noncomputable def item2021 : Nat → Nat := table64% "c2021.dat"

theorem checked2021 : tested item2021 547080395856 := by
  constructor <;> decide +kernel

noncomputable def item2023 : Nat → Nat := table64% "c2023.dat"

theorem checked2023 : tested item2023 630139975792 := by
  constructor <;> decide +kernel

noncomputable def item2024 : Nat → Nat := table64% "c2024.dat"

theorem checked2024 : tested item2024 2934303708864 := by
  constructor <;> decide +kernel

#print axioms checked2024

end CollatzLocal.Frugal.Gain.Books.Archive
end
