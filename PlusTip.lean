module
public import PlusW01
import all PlusD0105

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Pack CollatzLocal.Batch

theorem root : 134217727 ≤ 206 * (clean 6561 (full1 5) % base) := by
  decide +kernel

#print axioms root
end CollatzLocal.Narrow.RangePlus
end
