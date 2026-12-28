module
public import PlusD0200
public import PlusD0201
public import PlusD0202
public import PlusD0203
public import PlusD0204
public import PlusD0205
public import PlusD0206
public import PlusD0207
public import PlusD0208
public import PlusD0209
public import PlusD0210
public import PlusD0211

/-! Credit 2. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full2 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0200.read (h/9) else PlusD0201.read (h/9)) else (if (h%9) < 3 then PlusD0202.read (h/9) else PlusD0203.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0204.read (h/9) else PlusD0205.read (h/9)) else (if (h%9) < 7 then PlusD0206.read (h/9) else (if (h%9) < 8 then PlusD0207.read (h/9) else PlusD0208.read (h/9)))))
noncomputable def low2 (h : Nat) :=
  (if (h%3) < 1 then PlusD0209.read (h/3) else (if (h%3) < 2 then PlusD0210.read (h/3) else PlusD0211.read (h/3)))
#print axioms full2
#print axioms low2
end CollatzLocal.Narrow.RangePlus
end
