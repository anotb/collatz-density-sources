module
public import D37LowT284R0000

/-! Merge the checked partition at depth 284. -/
public section
namespace CollatzLocal.LowCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem layer284 : Span 284 600 94489280512 1 0 94489280512 15920 0 :=
  LowT284R0000

#print axioms layer284
end CollatzLocal.LowCheck
end
