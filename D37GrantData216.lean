module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1945 : Nat → Nat := table64% "c1945.dat"

theorem checked1945 : tested item1945 1549274233632 := by
  constructor <;> decide +kernel

noncomputable def item1946 : Nat → Nat := table64% "c1946.dat"

theorem checked1946 : tested item1946 2524001057024 := by
  constructor <;> decide +kernel

noncomputable def item1948 : Nat → Nat := table64% "c1948.dat"

theorem checked1948 : tested item1948 3241205072896 := by
  constructor <;> decide +kernel

noncomputable def item1949 : Nat → Nat := table64% "c1949.dat"

theorem checked1949 : tested item1949 1522178164736 := by
  constructor <;> decide +kernel

noncomputable def item1951 : Nat → Nat := table64% "c1951.dat"

theorem checked1951 : tested item1951 670933241312 := by
  constructor <;> decide +kernel

noncomputable def item1952 : Nat → Nat := table64% "c1952.dat"

theorem checked1952 : tested item1952 1609412589088 := by
  constructor <;> decide +kernel

#print axioms checked1952

end CollatzLocal.Frugal.Gain.Books.Archive
end
