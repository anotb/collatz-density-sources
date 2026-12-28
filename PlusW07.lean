module
public import PlusD0700
public import PlusD0701
public import PlusD0702
public import PlusD0703
public import PlusD0704
public import PlusD0705
public import PlusD0706
public import PlusD0707
public import PlusD0708
public import PlusD0709
public import PlusD0710
public import PlusD0711

/-! Credit 7. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full7 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0700.read (h/9) else PlusD0701.read (h/9)) else (if (h%9) < 3 then PlusD0702.read (h/9) else PlusD0703.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0704.read (h/9) else PlusD0705.read (h/9)) else (if (h%9) < 7 then PlusD0706.read (h/9) else (if (h%9) < 8 then PlusD0707.read (h/9) else PlusD0708.read (h/9)))))
noncomputable def low7 (h : Nat) :=
  (if (h%3) < 1 then PlusD0709.read (h/3) else (if (h%3) < 2 then PlusD0710.read (h/3) else PlusD0711.read (h/3)))
#print axioms full7
#print axioms low7
end CollatzLocal.Narrow.RangePlus
end
