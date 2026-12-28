module
public import PlusD1100
public import PlusD1101
public import PlusD1102
public import PlusD1103
public import PlusD1104
public import PlusD1105
public import PlusD1106
public import PlusD1107
public import PlusD1108
public import PlusD1109
public import PlusD1110
public import PlusD1111

/-! Credit 11. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full11 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD1100.read (h/9) else PlusD1101.read (h/9)) else (if (h%9) < 3 then PlusD1102.read (h/9) else PlusD1103.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD1104.read (h/9) else PlusD1105.read (h/9)) else (if (h%9) < 7 then PlusD1106.read (h/9) else (if (h%9) < 8 then PlusD1107.read (h/9) else PlusD1108.read (h/9)))))
noncomputable def low11 (h : Nat) :=
  (if (h%3) < 1 then PlusD1109.read (h/3) else (if (h%3) < 2 then PlusD1110.read (h/3) else PlusD1111.read (h/3)))
#print axioms full11
#print axioms low11
end CollatzLocal.Narrow.RangePlus
end
