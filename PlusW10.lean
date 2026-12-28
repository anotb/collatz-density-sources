module
public import PlusD1000
public import PlusD1001
public import PlusD1002
public import PlusD1003
public import PlusD1004
public import PlusD1005
public import PlusD1006
public import PlusD1007
public import PlusD1008
public import PlusD1009
public import PlusD1010
public import PlusD1011

/-! Credit 10. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full10 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD1000.read (h/9) else PlusD1001.read (h/9)) else (if (h%9) < 3 then PlusD1002.read (h/9) else PlusD1003.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD1004.read (h/9) else PlusD1005.read (h/9)) else (if (h%9) < 7 then PlusD1006.read (h/9) else (if (h%9) < 8 then PlusD1007.read (h/9) else PlusD1008.read (h/9)))))
noncomputable def low10 (h : Nat) :=
  (if (h%3) < 1 then PlusD1009.read (h/3) else (if (h%3) < 2 then PlusD1010.read (h/3) else PlusD1011.read (h/3)))
#print axioms full10
#print axioms low10
end CollatzLocal.Narrow.RangePlus
end
