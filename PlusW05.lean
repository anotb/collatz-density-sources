module
public import PlusD0500
public import PlusD0501
public import PlusD0502
public import PlusD0503
public import PlusD0504
public import PlusD0505
public import PlusD0506
public import PlusD0507
public import PlusD0508
public import PlusD0509
public import PlusD0510
public import PlusD0511

/-! Credit 5. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full5 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0500.read (h/9) else PlusD0501.read (h/9)) else (if (h%9) < 3 then PlusD0502.read (h/9) else PlusD0503.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0504.read (h/9) else PlusD0505.read (h/9)) else (if (h%9) < 7 then PlusD0506.read (h/9) else (if (h%9) < 8 then PlusD0507.read (h/9) else PlusD0508.read (h/9)))))
noncomputable def low5 (h : Nat) :=
  (if (h%3) < 1 then PlusD0509.read (h/3) else (if (h%3) < 2 then PlusD0510.read (h/3) else PlusD0511.read (h/3)))
#print axioms full5
#print axioms low5
end CollatzLocal.Narrow.RangePlus
end
