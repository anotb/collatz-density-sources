module
public import D37FrugalSheetRaw
public import D37FrugalComplete
public import D37Profile

/-! Mass and changes of normalization on the same stored pages.
The two profiles compared at a switch differ by one trit. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Finset Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
set_option exponentiation.threshold 500000

variable {c d : Config} {W V : ℕ → ℕ} {s x w t k a b u : ℕ}

theorem sum_digits {x n : ℕ} (h : x < base^n) :
    x % (base-1) ≤ ∑ i ∈ range n, digit x i := by
  have hm (k : ℕ) :
      vec k (digit x) ≡ (∑ i ∈ range k, digit x i) [MOD base-1] := by
    induction k with
    | zero => simp [vec,Nat.ModEq]
    | succ k ih =>
      rw [vec_last,sum_range_succ]
      have hb : base ≡ 1 [MOD base-1] := by decide +kernel
      have he := hb.pow k
      rw [one_pow] at he
      exact ih.add (by simpa only [one_mul] using he.mul_right (digit x k))
  have hh := hm n
  rw [vec_digit h] at hh
  exact Nat.le_trans (Nat.le_of_eq hh) (Nat.mod_le ..)

theorem cash_sum (W : ℕ → ℕ) (n : ℕ) :
    cash W 0 n = ∑ j ∈ range n, credit W j := by
  induction n with
  | zero => simp [cash]
  | succ n ih => rw [cash,zero_add,ih,sum_range_succ]

theorem split_sum (f : ℕ → ℕ) (hs : 0<s) (n : ℕ) :
    ∑ i ∈ range s, ∑ j ∈ range n, f (i+s*j) =
    ∑ t ∈ range (s*n), f t := by
  trans ∑ v ∈ range s ×ˢ range n, f (v.1+s*v.2)
  · rw [sum_product]
  refine sum_bij (fun v _ => v.1+s*v.2) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    apply mem_range.mpr
    have hh := Nat.mul_le_mul_left s (Nat.succ_le_of_lt (mem_range.mp hj))
    rw [Nat.mul_succ] at hh
    have := mem_range.mp hi
    omega
  · intro v hv y hy e
    have hi := mem_range.mp (mem_product.mp hv).1
    have hj := mem_range.mp (mem_product.mp hy).1
    have he := congrArg (·%s) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he
    rw [he] at e
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel e))
  · intro z hz
    exact ⟨(z%s,z/s),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr ((mem_range.mp hz).trans_eq
          (Nat.mul_comm _ _)))⟩,Nat.mod_add_div z s⟩
  · intros
    rfl

namespace Pages
variable (p : Pages c s W)

include p
theorem same (i : ℕ) (hi : i<s) (j : ℕ) (hj : j<N) :
    raw c (expand s W) (i+s*j) = digit (W i) j := by
  rw [p.read_raw, Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,Nat.add_zero,Nat.mod_eq_of_lt hj]

theorem total (h : c.total ≤ cash W 0 s) : HasTotal c (expand s W) := by
  unfold HasTotal
  rw [p.stride,← split_sum _ p.pos N]
  rw [cash_sum] at h
  refine h.trans (sum_le_sum fun i hi => ?_)
  rw [mem_range] at hi
  have he (j : ℕ) : (i+s*j)%3=i%3 := by simp [Nat.add_mod,Nat.mul_mod,p.triple]
  unfold credit
  split
  · exact Nat.zero_le _
  next hu =>
    have h0 := (size_eq p.suit p.range (p.within i hi hu)).1
    refine (sum_digits h0).trans_eq (sum_congr rfl fun j hj => ?_)
    rw [he,ite_eq_right hu,val_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ p.pos,Nat.div_eq_of_lt hi,Nat.zero_add]

theorem compare_unit (q : Pages d t V) (ht : s=3*t)
    (hu : d.vmax*u < high) (hw : c.vmax*w < high) (hi : x<s) (hl : x%3 ≠ 0)
    (h : Frugal.compare t u w W V x = true) (j : ℕ) (hj : j<N) :
    raw c (expand s W) (x+s*j) * w ≤ raw d (expand t V) (x+s*j) * u := by
  have hm := size_eq p.suit p.range (p.within x hi hl)
  have ha (i : ℕ) (hi' : i<N) : w * digit (W x) i < high := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right w (hm.2 i hi').2).trans_lt hw
  have hb (i : ℕ) (_ : i<N) : u * raw d (expand t V) (x+t*(3*i)) < high := by
    have hk : (x+t*(3*i))%3 ≠ 0 := by
      rw [Nat.add_mod,Nat.mul_mod t,q.triple]
      simpa using hl
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (raw_bound q.suit q.all hk).2).trans_lt hu
  simp only [Frugal.compare,Bool.or_eq_true,beq_iff_eq,hl,false_or] at h
  rw [q.raw_vec hl (by decide) (by decide),← vec_digit hm.1,vec_mul,vec_mul] at h
  have h' := leAll_spec ha hb h j hj
  rw [p.same _ hi _ hj, show s*j=t*(3*j) by rw [ht];ring, mul_comm _ w, mul_comm _ u]
  exact h'

end Pages

theorem sheet_at (h : sheet t u w W V a b = true) (ha : a ≤ x) (hb : x < a+b) :
    Frugal.compare t u w W V x = true := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [sheet,Bool.and_eq_true] at h
    by_cases e : x=a+b
    · rw [e];exact h.2
    exact ih h.1 (by omega)

theorem quotients (p : Pages c s W) (q : Pages d t V) (ht : s=3*t)
    (hu : d.vmax*u < high) (hw : c.vmax*w < high)
    (h : ∀ i<s, Frugal.compare t u w W V i = true) :
    Quotients c d (expand s W) (expand t V) u w := by
  intro i hi hl
  have ht₀ := Nat.mod_lt i p.pos
  have hj : i/s < N := by
    rw [p.stride,Nat.mul_comm] at hi
    exact (Nat.div_lt_iff_lt_mul p.pos).mpr hi
  have he := p.compare_unit q ht hu hw ht₀ (p.units hl) (h _ ht₀) _ hj
  rwa [Nat.mod_add_div] at he

#print axioms Pages.total
#print axioms Pages.compare_unit
#print axioms quotients
end CollatzLocal.Frugal
end
