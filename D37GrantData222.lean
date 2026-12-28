module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1999 : Nat → Nat := table64% "c1999.dat"

theorem checked1999 : tested item1999 1158407748448 := by
  constructor <;> decide +kernel

noncomputable def item2000 : Nat → Nat := table64% "c2000.dat"

theorem checked2000 : tested item2000 5600232343296 := by
  constructor <;> decide +kernel

noncomputable def item2002 : Nat → Nat := table64% "c2002.dat"

theorem checked2002 : tested item2002 1937358966752 := by
  constructor <;> decide +kernel

noncomputable def item2003 : Nat → Nat := table64% "c2003.dat"

theorem checked2003 : tested item2003 1218013601856 := by
  constructor <;> decide +kernel

noncomputable def item2005 : Nat → Nat := table64% "c2005.dat"

theorem checked2005 : tested item2005 1084413436256 := by
  constructor <;> decide +kernel

noncomputable def item2006 : Nat → Nat := table64% "c2006.dat"

theorem checked2006 : tested item2006 1143537519456 := by
  constructor <;> decide +kernel

#print axioms checked2006

end CollatzLocal.Frugal.Gain.Books.Archive
end
