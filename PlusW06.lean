module
public import PlusD0600
public import PlusD0601
public import PlusD0602
public import PlusD0603
public import PlusD0604
public import PlusD0605
public import PlusD0606
public import PlusD0607
public import PlusD0608
public import PlusD0609
public import PlusD0610
public import PlusD0611

/-! Credit 6. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full6 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0600.read (h/9) else PlusD0601.read (h/9)) else (if (h%9) < 3 then PlusD0602.read (h/9) else PlusD0603.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0604.read (h/9) else PlusD0605.read (h/9)) else (if (h%9) < 7 then PlusD0606.read (h/9) else (if (h%9) < 8 then PlusD0607.read (h/9) else PlusD0608.read (h/9)))))
noncomputable def low6 (h : Nat) :=
  (if (h%3) < 1 then PlusD0609.read (h/3) else (if (h%3) < 2 then PlusD0610.read (h/3) else PlusD0611.read (h/3)))
#print axioms full6
#print axioms low6
end CollatzLocal.Narrow.RangePlus
end
