module
public import PlusD0300
public import PlusD0301
public import PlusD0302
public import PlusD0303
public import PlusD0304
public import PlusD0305
public import PlusD0306
public import PlusD0307
public import PlusD0308
public import PlusD0309
public import PlusD0310
public import PlusD0311

/-! Credit 3. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full3 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0300.read (h/9) else PlusD0301.read (h/9)) else (if (h%9) < 3 then PlusD0302.read (h/9) else PlusD0303.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0304.read (h/9) else PlusD0305.read (h/9)) else (if (h%9) < 7 then PlusD0306.read (h/9) else (if (h%9) < 8 then PlusD0307.read (h/9) else PlusD0308.read (h/9)))))
noncomputable def low3 (h : Nat) :=
  (if (h%3) < 1 then PlusD0309.read (h/3) else (if (h%3) < 2 then PlusD0310.read (h/3) else PlusD0311.read (h/3)))
#print axioms full3
#print axioms low3
end CollatzLocal.Narrow.RangePlus
end
