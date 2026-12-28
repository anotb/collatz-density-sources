module
public import PlusD0900
public import PlusD0901
public import PlusD0902
public import PlusD0903
public import PlusD0904
public import PlusD0905
public import PlusD0906
public import PlusD0907
public import PlusD0908
public import PlusD0909
public import PlusD0910
public import PlusD0911

/-! Credit 9. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full9 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0900.read (h/9) else PlusD0901.read (h/9)) else (if (h%9) < 3 then PlusD0902.read (h/9) else PlusD0903.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0904.read (h/9) else PlusD0905.read (h/9)) else (if (h%9) < 7 then PlusD0906.read (h/9) else (if (h%9) < 8 then PlusD0907.read (h/9) else PlusD0908.read (h/9)))))
noncomputable def low9 (h : Nat) :=
  (if (h%3) < 1 then PlusD0909.read (h/3) else (if (h%3) < 2 then PlusD0910.read (h/3) else PlusD0911.read (h/3)))
#print axioms full9
#print axioms low9
end CollatzLocal.Narrow.RangePlus
end
