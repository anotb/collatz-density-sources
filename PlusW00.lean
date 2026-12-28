module
public import PlusD0000
public import PlusD0001
public import PlusD0002
public import PlusD0003
public import PlusD0004
public import PlusD0005
public import PlusD0006
public import PlusD0007
public import PlusD0008
public import PlusD0009
public import PlusD0010
public import PlusD0011

/-! Credit 0. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full0 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0000.read (h/9) else PlusD0001.read (h/9)) else (if (h%9) < 3 then PlusD0002.read (h/9) else PlusD0003.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0004.read (h/9) else PlusD0005.read (h/9)) else (if (h%9) < 7 then PlusD0006.read (h/9) else (if (h%9) < 8 then PlusD0007.read (h/9) else PlusD0008.read (h/9)))))
noncomputable def low0 (h : Nat) :=
  (if (h%3) < 1 then PlusD0009.read (h/3) else (if (h%3) < 2 then PlusD0010.read (h/3) else PlusD0011.read (h/3)))
#print axioms full0
#print axioms low0
end CollatzLocal.Narrow.RangePlus
end
