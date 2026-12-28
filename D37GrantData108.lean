module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item973 : Nat → Nat := table64% "c0973.dat"

theorem checked973 : tested item973 1769732374880 := by
  constructor <;> decide +kernel

noncomputable def item974 : Nat → Nat := table64% "c0974.dat"

theorem checked974 : tested item974 2873252732800 := by
  constructor <;> decide +kernel

noncomputable def item976 : Nat → Nat := table64% "c0976.dat"

theorem checked976 : tested item976 1744069599872 := by
  constructor <;> decide +kernel

noncomputable def item977 : Nat → Nat := table64% "c0977.dat"

theorem checked977 : tested item977 1542253979744 := by
  constructor <;> decide +kernel

noncomputable def item979 : Nat → Nat := table64% "c0979.dat"

theorem checked979 : tested item979 771017393760 := by
  constructor <;> decide +kernel

noncomputable def item980 : Nat → Nat := table64% "c0980.dat"

theorem checked980 : tested item980 2462545410976 := by
  constructor <;> decide +kernel

#print axioms checked980

end CollatzLocal.Frugal.Gain.Books.Archive
end
