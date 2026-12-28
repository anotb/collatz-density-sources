module
public import D37OriginTrit
public import D37OriginReset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open PhysicalProof

variable {w : Row} {x j : ℕ} {θ : ℝ}

def parcel (c b L : ℝ) (x : ℕ) :=
  if 0 < x ∧ (x:ℝ) ≤ L then e (-b)*((x:ℝ)^c/x) else 0

def earlyExit (w : Row) := parcel w.c w.B (3^23)
def smallRoot (w : Row) := parcel w.prev w.b (e w.t)

theorem parcel_nn (c b L : ℝ) (x : ℕ) : 0 ≤ parcel c b L x := by
  unfold parcel
  split
  · exact mul_nonneg (e_pos _).le (by positivity)
  · exact le_rfl

def parcelSheet (c b L : ℝ) : Sheet c b L (∑ x ∈ range roof, parcel c b L x) where
  site := (range roof).filter (fun x : ℕ => 0<x ∧ (x:ℝ) ≤ L)
  pay x := e (-b)*((x:ℝ)^c/x)
  size _ hx := (mem_filter.mp hx).2
  amount _ _ := le_rfl
  sum := by rw [sum_filter];exact le_rfl

theorem exit_bound (hw : Admissible w) :
    ∑ x ∈ range roof, earlyExit w x ≤ w.lowExit := w.low_sheet hw (parcelSheet _ _ _)

theorem small_bound (hw : Admissible w) :
    ∑ x ∈ range roof, smallRoot w x ≤ w.drop := w.small_sheet hw (parcelSheet _ _ _)

def exponent (w : Row) := w.c-w.prev-w.r

theorem root_shift (w : Row) (hx : 0<x) (hy : x<top) :
    e (-w.b)*(x:ℝ)^(w.prev-1) / (44*((x:ℝ)^(exponent w))^16) ≤
      e w.shiftExp /44 /x := by
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hl : 0 ≤ bits x := by simpa only [Nat.cast_zero] using bits_le (d:=0) (x:=x) hx
  have hu : bits x ≤ 14233 := by
    exact_mod_cast (bits_lt (n:=14233) hx hy).le
  have ha := mul_le_mul (le_max_right (0:ℝ) (w.prev-16*exponent w)) hu hl
    (le_max_left _ _)
  have he : e (-w.b + (w.prev-16*exponent w)*bits x) ≤ e w.shiftExp := by
    apply e_mono
    unfold Row.shiftExp
    unfold exponent at ha ⊢
    linarith only [ha]
  have hpow (d : ℝ) : e (d*bits x) = (x:ℝ)^d := by
    rw [mul_comm,e,Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
    exact congrArg (fun z : ℝ => z^d) (e_bits hx)
  rw [e_add,hpow,Real.rpow_sub hx',mul_comm (16:ℝ)] at he
  rw [show (16:ℝ) = ((16:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast hx'.le] at he
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ)≤44)) hx'.le)
  rw [Real.rpow_sub_one hx'.ne']
  ring

namespace Kernel.Rule
variable {k : Kernel} (p : Rule k)

def allowed (j x : ℕ) : Prop := 3^(depth j) ≤ x ∧ x ≤ top ∧ Odd x

def switchGrid (h : p.fits) (j : ℕ) : SwitchGrid where
  Q := 3^(depth j)
  odd := (by decide : Odd 3).pow
  sites := (range roof).filter (allowed j)
  K x := p.moment (j+1) x 0
  positive x := p.moment_nn _ x (by decide)
  mean := by rw [Nat.cast_pow,Nat.cast_ofNat];exact p.common_moment h j (by decide)
  window _ hx := (mem_filter.mp hx).2

def piece (w : Row) (x j : ℕ) :=
  (if allowed j x then p.moment (j+1) (x%3^(depth j)) 0/x else 0) *
    e w.shiftExp/44 /p.growth^(j+1)

def replacement (w : Row) (x : ℕ) := ∑ j ∈ range 8980, p.piece w x j

theorem piece_nn (w : Row) (x j : ℕ) : 0 ≤ p.piece w x j := by
  apply div_nonneg _ (pow_nonneg p.growth_pos.le _)
  apply div_nonneg _ (by norm_num : (0:ℝ)≤44)
  apply mul_nonneg _ (e_pos _).le
  split
  · exact div_nonneg (p.moment_nn _ _ (by decide)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem replacement_nn (w : Row) (x : ℕ) : 0 ≤ p.replacement w x :=
  sum_nonneg fun j _ => p.piece_nn w x j

theorem replacement_bound (h : p.fits) (hs : p.s=w.slope) (hw : Admissible w) :
    ∑ x ∈ range roof, p.replacement w x ≤ w.change := by
  refine Switch.bound ⟨p.switchGrid h,?_⟩ hw
  unfold replacement
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  unfold piece growth
  rw [hs,← sum_div,← sum_div,← sum_mul]
  unfold SwitchGrid.weight switchGrid
  rw [sum_filter]

theorem replace_root (h : p.fits) (hw : Admissible w) (ht : 1≤θ) (hy : x<top)
    (ho : Odd x) (hu : x%3≠0) :
    e (-w.b)*(x:ℝ)^(w.prev-1) *
      max 0 (1-(x:ℝ)^(exponent w)*k.gain (horizon θ x) x 0/k.value x 0) ≤
        p.replacement w x := by
  have hx : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x from ho.pos)
  have hr : 1 ≤ (x:ℝ)^(exponent w) := Real.one_le_rpow hx (by
    unfold exponent;linarith only [hw.root])
  refine (mul_le_mul_of_nonneg_left (p.hinge (horizon θ x) hu (by decide : 0≤11) hr)
    (mul_nonneg (e_pos _).le (by positivity))).trans ?_
  rw [show ∀ a b c : ℝ, a*(b/c) = a/c*b from fun a b c => by ring]
  refine (mul_le_mul_of_nonneg_right (root_shift w ho.pos hy)
    (p.tail_nn _ x (by decide))).trans ?_
  unfold tail replacement
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (horizon_bound θ x))
    (fun j _ _ => p.piece_nn w x j))
  apply sum_le_sum
  intro j hj
  have hc := (horizon_test ht hy (Nat.succ_pos j)).mp (mem_range.mp hj)
  have hd : 3^(depth j) ≤ x := by
    have h₀ := (le_mul_of_one_le_right
      (Nat.cast_nonneg (α:=ℝ) (Ray.D (21+(j+1)) 0)) ht).trans hc
    simp only [Ray.D,pow_zero,one_mul] at h₀
    exact_mod_cast h₀
  rw [piece,ite_eq_left (show allowed j x from ⟨hd,hy.le,ho⟩),
    p.common_moment_value h j x (by decide)]
  exact le_of_eq (by ring)

#print axioms replacement_bound
#print axioms replace_root

end Kernel.Rule

variable {n y : ℕ} {θ : ℝ}

theorem discard (hc : changeAt (n+1)) (hd : ¬saved (n+1) y) :
    (y:ℝ) ≤ e (phase (n+1)).t := by
  have hn : n=44345 ∨ n=74726 ∨ n=99307 := by unfold changeAt at hc;omega
  rcases hn with rfl|rfl|rfl
  · have hl : y<2^942 := lt_of_not_ge fun h => hd ⟨fun _ => h,by intro e; contradiction,by intro e; contradiction⟩
    rw [show (phase (44345+1)).t = ((942:ℕ):ℝ) by norm_num [phase,first,second,third],e_nat]
    exact_mod_cast hl.le
  · have hl : y<2^2209 := lt_of_not_ge fun h => hd ⟨by intro e; contradiction,fun _ => h,by intro e; contradiction⟩
    rw [show (phase (74726+1)).t = ((2209:ℕ):ℝ) by norm_num [phase,first,second,third],e_nat]
    exact_mod_cast hl.le
  · have hl : y<2^3871 := lt_of_not_ge fun h => hd ⟨by intro e; contradiction,by intro e; contradiction,fun _ => h⟩
    rw [show (phase (99307+1)).t = ((3871:ℕ):ℝ) by norm_num [phase,first,second,third],e_nat]
    exact_mod_cast hl.le

theorem switch_weight (w : Row) (hy : 0<y) :
    e (-w.b)*(y:ℝ)^(w.prev-1) *
       (e (w.b-w.B)*(y:ℝ)^(exponent w)) =
      e (-w.B-w.r*bits y)*(y:ℝ)^(w.c-1) := by
  have h : 0 < (y:ℝ) := by exact_mod_cast hy
  rw [mul_mul_mul_comm,← e_add,← Real.rpow_add h,sub_eq_add_neg (-w.B),e_add (-w.B),
      ← neg_mul, mul_comm (-w.r),show e (bits y * -w.r) =
        (y:ℝ)^(-w.r) from by
          rw [e,Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
          exact congrArg (fun z : ℝ => z^(-w.r)) (e_bits hy),
      mul_assoc,← Real.rpow_add h]
  rw [show -w.b+(w.b-w.B) = -w.B by ring,
    show w.prev-1+exponent w = -w.r + (w.c-1) by unfold exponent;ring]

theorem Kernel.fresh (k : Kernel) (ho : Odd y) (hu : y%3 ≠ 0) (m : ℕ) :
    k.G 0 y m = k.gain m y 0 := by
  have h := k.val_physical ho hu 0 m 1
  simp only [tag,label,ite_self] at h
  exact h.symm

theorem Kernel.convert_start (k : Kernel) (w : Row) (ho : Odd y) (hu : y%3≠0) (m : ℕ)
    {v : ℝ} (hv : 0 < v ∧ v ≤ 1) (hc : v ≤ e (w.b-w.B)*k.value y 0) :
    e (-w.b)*(y:ℝ)^(w.prev-1) *v ≤
      e (-w.B-w.r*bits y)*(y:ℝ)^(w.c-1) * k.G 0 y m +
      e (-w.b)*(y:ℝ)^(w.prev-1) *
        max 0 (1-(y:ℝ)^(exponent w)*k.gain m y 0/k.value y 0) := by
  have hu' : 0 < k.value y 0 := by
    rw [value,ite_eq_right hu]
    exact (k.cap _ _ hu (by decide)).1
  have hz := div_nonneg (mul_nonneg (by positivity : 0 ≤ (y:ℝ)^(exponent w))
    (show 0 ≤ k.gain m y 0 from k.val_nn _ _ (by decide) zero_le_one)) hu'.le
  have hh := Bellman.convert _ _ _ _ hv.1.le hv.2 hc hz
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (e_pos _).le
    (by positivity : 0 ≤ (y:ℝ)^(w.prev-1)))).trans_eq ?_
  rw [mul_add,← switch_weight w ho.pos,k.fresh ho hu]
  congr 1
  field_simp

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

structure Comparisons : Prop where
  first : Profile.Quotients Profile.primary Profile.second U t.A 1079508992 1080131584
  second : Profile.Quotients Profile.second Profile.third t.A t.B 1445560320 3053728629

theorem fit :
    t.a₀.fits ∧ t.a₁.fits ∧ t.a₂.fits ∧ t.a₃.fits := by
  unfold Kernel.Rule.fits
  rw [t.depths.1,t.depths.2.1,t.depths.2.2.1,t.depths.2.2.2]
  decide

theorem compared (q : t.Comparisons) (hc : changeAt (n+1)) (hu : y%3≠0) :
    (t.policy n).v (index n+1) y ≤
      e ((phase (n+1)).b-(phase (n+1)).B)*(t.policy (n+1)).value y 0 := by
  rw [Kernel.value,ite_eq_right hu]
  have hn : n=44345 ∨ n=74726 ∨ n=99307 := by unfold changeAt at hc;omega
  rcases hn with rfl|rfl|rfl
  · rw [show phase (44345+1) = first from rfl,
        show first.b-first.B = 420/1000 by norm_num [first]]
    exact Profile.switch₁ t.primary t.next q.first y
  · rw [show phase (74726+1) = second from rfl,
        show second.b-second.B = 415/1000 by norm_num [second]]
    exact Profile.switch₂ t.next t.late q.second y
  · rw [show phase (99307+1) = third from rfl,
        show third.b-third.B = ((14:ℕ):ℝ) by norm_num [third],e_nat]
    exact Profile.Credit.final_switch t.late t.credit hu

theorem discarded (he : eligible θ (collatzAccel y) y) (hn : date θ (collatzAccel y)=n)
    (hc : changeAt (n+1)) (hd : ¬saved (n+1) y) :
    t.loss θ y ≤ smallRoot (phase (n+1)) y := by
  have hx := he.2.2.1.pos
  refine ((t.pay_le he).trans (t.switch_cap he hn hc)).trans ?_
  rw [smallRoot,parcel,ite_eq_left (And.intro hx (discard hc hd)),
      Real.rpow_sub_one (by exact_mod_cast hx.ne' : (y:ℝ)≠0)]
  exact mul_le_of_le_one_right (mul_nonneg (e_pos _).le (by positivity))
    ((t.policy n).v_ok he.2.2.2.1 _).2

theorem retained (q : t.Comparisons) (ht : 1≤θ) (he : eligible θ (collatzAccel y) y)
    (hn : date θ (collatzAccel y)=n) (hc : changeAt (n+1)) (hi : inside θ y)
    (hs : saved (n+1) y) (p : (t.policy (n+1)).Rule) (hp : p.fits)
    (hw : Admissible (phase (n+1))) :
    t.loss θ y ≤ p.replacement (phase (n+1)) y := by
  have h := (eligible_parent he).1
  have h₁ := he.2.2
  rw [hn] at h h₁
  have hl := Live.child h h₁ hi hs
  have h₂ : signed U θ y ≤ 0 := by
    by_contra! hs'
    exact (not_lt_of_ge h.spec.2.1.1) (t.first_positive hs').2
  have h₃ : t.internal θ y = t.received θ y := ite_eq_right (fun hb => hi.2.not_ge hb.1)
  have h₄ := ((t.switch_cap he hn hc).trans ((t.policy (n+1)).convert_start _
    h₁.1 h₁.2.1 (horizon θ y) ((t.policy n).v_ok h₁.2.1 _) (t.compared q hc h₁.2.1))).trans
      (add_le_add le_rfl (p.replace_root hp hw ht hi.2 h₁.1 h₁.2.1))
  rw [loss,t.due_eq ht hl,price,rootAt,(tier hc).2.1,Function.iterate_zero_apply,
    Nat.cast_zero,mul_zero,sub_zero,h₃]
  exact max_le (p.replacement_nn _ _) (by linarith only [h₂,h₄])

#print axioms compared
#print axioms discarded
#print axioms retained

end Tables

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
