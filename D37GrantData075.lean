module
public import D37GrantBookRaw
meta import D37GrantRead

public section
namespace CollatzLocal.Frugal.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item676 : Nat → Nat := table64% "c0676.dat"

theorem checked676 : tested item676 1837977339552 := by
  constructor <;> decide +kernel

noncomputable def item677 : Nat → Nat := table64% "c0677.dat"

theorem checked677 : tested item677 1394716752032 := by
  constructor <;> decide +kernel

noncomputable def item679 : Nat → Nat := table64% "c0679.dat"

theorem checked679 : tested item679 1304999638784 := by
  constructor <;> decide +kernel

noncomputable def item680 : Nat → Nat := table64% "c0680.dat"

theorem checked680 : tested item680 713702643456 := by
  constructor <;> decide +kernel

noncomputable def item682 : Nat → Nat := table64% "c0682.dat"

theorem checked682 : tested item682 1193618814560 := by
  constructor <;> decide +kernel

noncomputable def item683 : Nat → Nat := table64% "c0683.dat"

theorem checked683 : tested item683 1476700753536 := by
  constructor <;> decide +kernel

#print axioms checked683

end CollatzLocal.Frugal.Gain.Books.Archive
end
