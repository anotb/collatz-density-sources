module
public import PlusD0100
public import PlusD0101
public import PlusD0102
public import PlusD0103
public import PlusD0104
public import PlusD0105
public import PlusD0106
public import PlusD0107
public import PlusD0108
public import PlusD0109
public import PlusD0110
public import PlusD0111

/-! Credit 1. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full1 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0100.read (h/9) else PlusD0101.read (h/9)) else (if (h%9) < 3 then PlusD0102.read (h/9) else PlusD0103.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0104.read (h/9) else PlusD0105.read (h/9)) else (if (h%9) < 7 then PlusD0106.read (h/9) else (if (h%9) < 8 then PlusD0107.read (h/9) else PlusD0108.read (h/9)))))
noncomputable def low1 (h : Nat) :=
  (if (h%3) < 1 then PlusD0109.read (h/3) else (if (h%3) < 2 then PlusD0110.read (h/3) else PlusD0111.read (h/3)))
#print axioms full1
#print axioms low1
end CollatzLocal.Narrow.RangePlus
end
