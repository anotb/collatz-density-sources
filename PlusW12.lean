module
public import PlusD1200
public import PlusD1201
public import PlusD1202
public import PlusD1203
public import PlusD1204
public import PlusD1205
public import PlusD1206
public import PlusD1207
public import PlusD1208
public import PlusD1209
public import PlusD1210
public import PlusD1211

/-! Credit 12. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full12 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD1200.read (h/9) else PlusD1201.read (h/9)) else (if (h%9) < 3 then PlusD1202.read (h/9) else PlusD1203.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD1204.read (h/9) else PlusD1205.read (h/9)) else (if (h%9) < 7 then PlusD1206.read (h/9) else (if (h%9) < 8 then PlusD1207.read (h/9) else PlusD1208.read (h/9)))))
noncomputable def low12 (h : Nat) :=
  (if (h%3) < 1 then PlusD1209.read (h/3) else (if (h%3) < 2 then PlusD1210.read (h/3) else PlusD1211.read (h/3)))
#print axioms full12
#print axioms low12
end CollatzLocal.Narrow.RangePlus
end
