module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item2008 : Nat → Nat := table64% "c2008.dat"

theorem checked2008 : tested item2008 2035114071104 := by
  constructor <;> decide +kernel

noncomputable def item2009 : Nat → Nat := table64% "c2009.dat"

theorem checked2009 : tested item2009 1718149043968 := by
  constructor <;> decide +kernel

noncomputable def item2011 : Nat → Nat := table64% "c2011.dat"

theorem checked2011 : tested item2011 2375399586688 := by
  constructor <;> decide +kernel

noncomputable def item2012 : Nat → Nat := table64% "c2012.dat"

theorem checked2012 : tested item2012 1366746893072 := by
  constructor <;> decide +kernel

noncomputable def item2014 : Nat → Nat := table64% "c2014.dat"

theorem checked2014 : tested item2014 793882239168 := by
  constructor <;> decide +kernel

noncomputable def item2015 : Nat → Nat := table64% "c2015.dat"

theorem checked2015 : tested item2015 3690440458624 := by
  constructor <;> decide +kernel

#print axioms checked2015

end CollatzLocal.Frugal.Gain.Books.Archive
end
