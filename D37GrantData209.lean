module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1882 : Nat → Nat := table64% "c1882.dat"

theorem checked1882 : tested item1882 685839520592 := by
  constructor <;> decide +kernel

noncomputable def item1883 : Nat → Nat := table64% "c1883.dat"

theorem checked1883 : tested item1883 5680553170048 := by
  constructor <;> decide +kernel

noncomputable def item1885 : Nat → Nat := table64% "c1885.dat"

theorem checked1885 : tested item1885 1752341086464 := by
  constructor <;> decide +kernel

noncomputable def item1886 : Nat → Nat := table64% "c1886.dat"

theorem checked1886 : tested item1886 600711878544 := by
  constructor <;> decide +kernel

noncomputable def item1888 : Nat → Nat := table64% "c1888.dat"

theorem checked1888 : tested item1888 3510906272320 := by
  constructor <;> decide +kernel

noncomputable def item1889 : Nat → Nat := table64% "c1889.dat"

theorem checked1889 : tested item1889 3375393831488 := by
  constructor <;> decide +kernel

#print axioms checked1889

end CollatzLocal.Frugal.Gain.Books.Archive
end
