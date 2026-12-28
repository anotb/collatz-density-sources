module
public import D37LowLayer32
public import D37LowLayer84
public import D37LowLayer154
public import D37LowLayer284
public import D37LowBound

/-! The complete small-start interval, with the odd-step clock. -/
public section
namespace CollatzLocal.LowCheck
open CollatzPosDens Narrow.DensityRoute.Port.Source

theorem empty37 : Batch.remaining 94489280512 600 = 0 :=
  empty_of_layers layer32 layer84 layer154 layer284

theorem odd37 (z : ℕ) (ho : Odd z) (hz : z < 94489280512) :
    ∃ i ≤ 4904, collatzAccel^[i] z = 1 :=
  Small.odd_start empty37 z ho hz

theorem low : Narrow.DensityRoute.Port.Source.Low := Small.low_of_empty empty37

#print axioms empty37
#print axioms odd37
#print axioms low
end CollatzLocal.LowCheck
end
