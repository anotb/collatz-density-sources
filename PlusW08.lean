module
public import PlusD0800
public import PlusD0801
public import PlusD0802
public import PlusD0803
public import PlusD0804
public import PlusD0805
public import PlusD0806
public import PlusD0807
public import PlusD0808
public import PlusD0809
public import PlusD0810
public import PlusD0811

/-! Credit 8. Split the full row into nine files and the projection into three. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus

noncomputable def full8 (h : Nat) :=
  (if (h%9) < 4 then (if (h%9) < 2 then (if (h%9) < 1 then PlusD0800.read (h/9) else PlusD0801.read (h/9)) else (if (h%9) < 3 then PlusD0802.read (h/9) else PlusD0803.read (h/9))) else (if (h%9) < 6 then (if (h%9) < 5 then PlusD0804.read (h/9) else PlusD0805.read (h/9)) else (if (h%9) < 7 then PlusD0806.read (h/9) else (if (h%9) < 8 then PlusD0807.read (h/9) else PlusD0808.read (h/9)))))
noncomputable def low8 (h : Nat) :=
  (if (h%3) < 1 then PlusD0809.read (h/3) else (if (h%3) < 2 then PlusD0810.read (h/3) else PlusD0811.read (h/3)))
#print axioms full8
#print axioms low8
end CollatzLocal.Narrow.RangePlus
end
