module
public import PlusD0400
public import PlusD0401
public import PlusD0402
public import PlusD0403
public import PlusD0404
public import PlusD0405
public import PlusD0406
public import PlusD0407
public import PlusD0408
public import PlusD0409
public import PlusD0410
public import PlusD0411

/-! Credit 4. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full4 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0400.read (h/9) else PlusD0401.read (h/9)) else (if (h%9) < 3 then PlusD0402.read (h/9) else PlusD0403.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0404.read (h/9) else PlusD0405.read (h/9)) else (if (h%9) < 7 then PlusD0406.read (h/9) else (if (h%9) < 8 then PlusD0407.read (h/9) else PlusD0408.read (h/9)))))
noncomputable def low4 (h : Nat) :=
  (if (h%3) < 1 then PlusD0409.read (h/3) else (if (h%3) < 2 then PlusD0410.read (h/3) else PlusD0411.read (h/3)))
#print axioms full4
#print axioms low4
end CollatzLocal.Narrow.RangePlus
end
