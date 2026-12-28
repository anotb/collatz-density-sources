module
public import PlusD1300
public import PlusD1301
public import PlusD1302
public import PlusD1303
public import PlusD1304
public import PlusD1305
public import PlusD1306
public import PlusD1307
public import PlusD1308
public import PlusD1309
public import PlusD1310
public import PlusD1311

/-! Credit 13. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full13 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD1300.read (h/9) else PlusD1301.read (h/9)) else (if (h%9) < 3 then PlusD1302.read (h/9) else PlusD1303.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD1304.read (h/9) else PlusD1305.read (h/9)) else (if (h%9) < 7 then PlusD1306.read (h/9) else (if (h%9) < 8 then PlusD1307.read (h/9) else PlusD1308.read (h/9)))))
noncomputable def low13 (h : Nat) :=
  (if (h%3) < 1 then PlusD1309.read (h/3) else (if (h%3) < 2 then PlusD1310.read (h/3) else PlusD1311.read (h/3)))
#print axioms full13
#print axioms low13
end CollatzLocal.Narrow.RangePlus
end
