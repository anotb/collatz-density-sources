module
public import D37LowT154R0000
public import D37LowT154R0001
public import D37LowT154R0002
public import D37LowT154R0003
public import D37LowT154R0004
public import D37LowT154R0005
public import D37LowT154R0006
public import D37LowT154R0007
public import D37LowT154R0008
public import D37LowT154R0009
public import D37LowT154R0010
public import D37LowT154R0011
public import D37LowT154R0012
public import D37LowT154R0013
public import D37LowT154R0014
public import D37LowT154R0015
public import D37LowT154R0016
public import D37LowT154R0017
public import D37LowT154R0018

/-! Merge the checked partition at depth 154. -/
public section
namespace CollatzLocal.LowCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem layer154 : Span 154 284 94489280512 1 0 94489280512 2663281 15920 :=
  (Span.join (Span.join (Span.join (Span.join LowT154R0000
    LowT154R0001)
    (Span.join LowT154R0002
    LowT154R0003))
    (Span.join (Span.join LowT154R0004
    LowT154R0005)
    (Span.join LowT154R0006
    (Span.join LowT154R0007
    LowT154R0008))))
    (Span.join (Span.join (Span.join LowT154R0009
    LowT154R0010)
    (Span.join LowT154R0011
    (Span.join LowT154R0012
    LowT154R0013)))
    (Span.join (Span.join LowT154R0014
    LowT154R0015)
    (Span.join LowT154R0016
    (Span.join LowT154R0017
    LowT154R0018)))))

#print axioms layer154
end CollatzLocal.LowCheck
end
