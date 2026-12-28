module
public import D37SourceLattice
public import D37ProfileCredit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A direct path construction for all record horizons from finite
conditional transition rows. Physical integer visits are not randomized. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

structure Trace (s μ : ℝ) where
  nodes : ℕ → Finset ℕ
  parent : ℕ → ℕ → ℕ
  digit : ℕ → ℕ → ℕ
  price : ℕ → ℕ → ℕ → ℝ
  prob : ℕ → ℕ → ℝ
  initial : (∑ i ∈ nodes 0, prob 0 i) ≤ μ
  nonneg : ∀ j ≤ 8980, ∀ i ∈ nodes j, 0 ≤ prob j i
  edge : ∀ j < 8980, ∀ i ∈ nodes (j+1), parent j i ∈ nodes j ∧ digit j i < 3
  positive : ∀ j < 8980, ∀ i ∈ nodes j, ∀ d < 3, 0 < price j i d
  checked : ∀ j < 8980, ∀ i ∈ nodes j, ∑ d ∈ range 3, price j i d^16 ≤ 3
  lift : ∀ j < 8980, ∀ i ∈ nodes j, ∀ d < 3,
      (∑ y ∈ nodes (j+1) with parent j y=i ∧ digit j y=d, prob (j+1) y) = prob j i/3

namespace Trace
variable {s μ : ℝ} (t : Trace s μ)

def branch (j i : ℕ) := (t.nodes (j+1)).filter fun x => t.parent j x=i

theorem transition {j : ℕ} (hj : j < 8980) (f : ℕ → ℕ → ℝ) :
    (∑ x ∈ t.nodes (j+1), t.prob (j+1) x * f (t.parent j x) (t.digit j x)) =
      ∑ i ∈ t.nodes j, t.prob j i * (∑ d ∈ range 3, f i d)/3 := by
  rw [← sum_fiberwise_of_maps_to (t:=t.nodes j) (s:=t.nodes (j+1))
    (g:=t.parent j) (fun x hx => (t.edge j hj x hx).1)]
  refine sum_congr rfl ?_
  intro i hi
  change (∑ y ∈ t.branch j i, t.prob (j+1) y * f (t.parent j y) (t.digit j y)) = _
  rw [← sum_fiberwise_of_maps_to (t:=range 3) (s:=t.branch j i) (g:=t.digit j)
    (fun x hx => mem_range.mpr (t.edge j hj x (mem_filter.mp hx).1).2)]
  rw [mul_sum,sum_div]
  refine sum_congr rfl ?_
  intro d hd
  have he : (∑ x ∈ (t.branch j i).filter (fun x => t.digit j x=d), t.prob (j+1) x)
      = t.prob j i/3 := by
    rw [branch,filter_filter]
    exact t.lift j hj i hi d (mem_range.mp hd)
  calc
    _ = ∑ x ∈ (t.branch j i).filter (fun x => t.digit j x=d), t.prob (j+1) x * f i d := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      rw [(mem_filter.mp ha).2,hb]
    _ = _ := by rw [← sum_mul,he];ring

def back (w : Trace s μ) (j : ℕ) : ℕ → ℕ → ℕ
  | 0,i => i
  | n+1,i => w.parent j (back w (j+1) n i)

def anc (j i : ℕ) := t.back j (8980-j) i

theorem anc_step {j : ℕ} (hj : j < 8980) (i : ℕ) :
    t.anc j i = t.parent j (t.anc (j+1) i) := by
  unfold anc
  rw [show 8980-j = (8980-(j+1))+1 by omega,back]

theorem backwards (j n : ℕ) (hn : j+n ≤ 8980) {i : ℕ} (hi : i ∈ t.nodes (j+n)) :
    t.back j n i ∈ t.nodes j := by
  induction n generalizing j with
  | zero => exact hi
  | succ n ih =>
    rw [back]
    exact (t.edge j (by omega) _ (ih (j+1) (by omega) (by
      rw [show j+1+n=j+(n+1) by omega];exact hi))).1

theorem present {j : ℕ} (hj : j ≤ 8980) {i : ℕ} (hi : i ∈ t.nodes 8980) :
    t.anc j i ∈ t.nodes j := by
  unfold anc
  exact t.backwards _ _ (by omega) (by rw [Nat.add_sub_of_le hj];exact hi)

theorem marginal' (j n : ℕ) (hn : j+n ≤ 8980) (f : ℕ → ℝ) :
    (∑ i ∈ t.nodes (j+n), t.prob (j+n) i * f (t.back j n i)) =
      ∑ i ∈ t.nodes j, t.prob j i * f i := by
  induction n generalizing j f with
  | zero => rfl
  | succ n ih =>
    rw [show j+(n+1) = j+1+n by omega]
    calc
      _ = ∑ i ∈ t.nodes (j+1), t.prob (j+1) i * f (t.parent j i) :=
        ih (j+1) (by omega) (fun i => f (t.parent j i))
      _ = _ := by
        refine (t.transition (j:=j) (by omega) (fun i _ => f i)).trans ?_
        refine sum_congr rfl ?_
        intro i _
        rw [sum_const,card_range,nsmul_eq_mul]
        push_cast
        ring

theorem marginal {j : ℕ} (hj : j ≤ 8980) (f : ℕ → ℝ) :
    (∑ i ∈ t.nodes 8980, t.prob 8980 i * f (t.anc j i)) =
      ∑ i ∈ t.nodes j, t.prob j i * f i := by
  have h := t.marginal' j (8980-j) (by omega) f
  rw [Nat.add_sub_of_le hj] at h
  exact h

def Z (w : Trace s μ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | j+1,i => Z w j (w.parent j i) * w.price j (w.parent j i) (w.digit j i)^16

def Y (w : Trace s μ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | j+1,i => Y w j (w.parent j i) * e (s/16) / w.price j (w.parent j i) (w.digit j i)

def M (w : Trace s μ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | j+1,i => min (M w j (w.parent j i)) (w.Y (j+1) i)

theorem Y_pos (j : ℕ) (hj : j ≤ 8980) {i : ℕ} (hi : i ∈ t.nodes j) :
    0 < t.Y j i := by
  induction j generalizing i with
  | zero => rw [Y];norm_num
  | succ j ih =>
    obtain ⟨ha,hb⟩ := t.edge j (by omega) i hi
    rw [Y]
    exact div_pos (mul_pos (ih (by omega) ha) (e_pos _)) (t.positive j (by omega) _ ha _ hb)

theorem M_nn (j : ℕ) (hj : j ≤ 8980) {i : ℕ} (hi : i ∈ t.nodes j) :
    0 ≤ t.M j i := by
  induction j generalizing i with
  | zero => rw [M];norm_num
  | succ j ih =>
    rw [M]
    exact le_min (ih (by omega) (t.edge j (by omega) i hi).1) (t.Y_pos _ hj hi).le

theorem Z_pos (j : ℕ) (hj : j ≤ 8980) {i : ℕ} (hi : i ∈ t.nodes j) :
    0 < t.Z j i := by
  induction j generalizing i with
  | zero => rw [Z];norm_num
  | succ j ih =>
    obtain ⟨ha,hb⟩ := t.edge j (by omega) i hi
    rw [Z]
    exact mul_pos (ih (by omega) ha) (pow_pos (t.positive j (by omega) _ ha _ hb) _)

theorem balance (j : ℕ) (hj : j ≤ 8980) {i : ℕ} (hi : i ∈ t.nodes j) :
    e (s*j) = t.Y j i^16 * t.Z j i := by
  induction j generalizing i with
  | zero => simp [Y,Z,e]
  | succ j ih =>
    obtain ⟨ha,hb⟩ := t.edge j (by omega) i hi
    have hp := t.positive j (by omega) _ ha _ hb
    have h : e s = e (s/16)^16 := by
      unfold e
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,e_add,ih (by omega) ha,h,Y,Z,
        div_pow,mul_pow]
    field_simp

theorem releaseAt {j : ℕ} (hj : j < 8980) :
    Nonempty (Release
      (∑ i ∈ t.nodes 8980, t.prob 8980 i*((t.M j (t.anc j i))^17*t.Z j (t.anc j i)))
      (∑ i ∈ t.nodes 8980, t.prob 8980 i*((t.M j (t.anc j i))^17*t.Z (j+1) (t.anc (j+1) i)))) := by
  let C := fun x : ℕ => t.prob j x*(t.M j x^17*t.Z j x)
  refine ⟨⟨t.nodes j,C,t.price j,?_,t.checked j hj,
    t.marginal hj.le (fun x => t.M j x^17*t.Z j x),?_⟩⟩
  · intro i hi
    exact mul_nonneg (t.nonneg j hj.le _ hi)
      (mul_nonneg (pow_nonneg (t.M_nn j hj.le hi) _) (t.Z_pos j hj.le hi).le)
  · let f := fun x d => (t.M j x)^17*(t.Z j x*t.price j x d^16)
    calc
      _ = ∑ i ∈ t.nodes 8980, t.prob 8980 i *
          f (t.parent j (t.anc (j+1) i)) (t.digit j (t.anc (j+1) i)) := by
        apply sum_congr rfl
        intro i _
        rw [t.anc_step hj,Z]
      _ = ∑ y ∈ t.nodes (j+1), t.prob (j+1) y *
          f (t.parent j y) (t.digit j y) :=
        t.marginal (j:=j+1) (by omega) (fun y => f (t.parent j y) (t.digit j y))
      _ = _ := by
        rw [t.transition hj f]
        apply sum_congr rfl
        intro x _
        unfold f C
        rw [← mul_sum,← mul_sum]
        ring

def records : Records s μ := by
  refine ⟨t.nodes 8980,t.prob 8980,(fun j i => t.M j (t.anc j i)),
    (fun j i => t.Z j (t.anc j i)),(fun j i => t.Y (j+1) (t.anc (j+1) i)),
    t.nonneg _ le_rfl,?_,?_,?_,?_,?_,fun j hj => Classical.choice (t.releaseAt hj),?_⟩
  · have h := t.marginal (j:=0) (by decide) (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans_le t.initial
  · exact fun j hj i hi => (t.Z_pos j hj (t.present hj hi)).le
  · exact fun j hj i hi => (t.Y_pos (j+1) (by omega)
      (t.present (j:=j+1) (by omega) hi)).le
  · exact fun j hj i hi => t.balance (j+1) (by omega)
      (t.present (j:=j+1) (by omega) hi)
  · intro j hj i
    rw [M,t.anc_step hj]
  · intro i _
    exact ⟨rfl,rfl⟩

#print axioms transition
#print axioms balance
#print axioms records

def increment (j i : ℕ) : ℝ :=
  t.prob (j+1) i * (t.M j (t.parent j i)-t.M (j+1) i)

theorem increment_nonneg {j i : ℕ} (hj : j < 8980) (hi : i ∈ t.nodes (j+1)) :
    0 ≤ t.increment j i := by
  rw [increment,M]
  exact mul_nonneg (t.nonneg (j+1) (by omega) i hi) (sub_nonneg.mpr (min_le_left _ _))

theorem delta {j : ℕ} (hj : j < 8980) :
    t.records.delta j = ∑ i ∈ t.nodes (j+1), t.increment j i := by
  change (∑ i ∈ t.nodes 8980, t.prob 8980 i *
    (t.M j (t.anc j i) - t.M (j+1) (t.anc (j+1) i))) = _
  refine Eq.trans (sum_congr rfl ?_)
    (t.marginal (j:=j+1) (by omega) (fun i => t.M j (t.parent j i) - t.M (j+1) i))
  intro i _
  rw [t.anc_step hj]

/-- The spatial increment associated to a trit class. The probability
already includes the uniform input-grid weight. -/
def physical (b j : ℕ) (address : ℕ → ℕ) (x : ℕ) : ℝ :=
  (3:ℝ)^b * (∑ i ∈ t.nodes (j+1) with address i=x, t.increment j i)

theorem physical_nn {j : ℕ} (hj : j < 8980) (b : ℕ) (address : ℕ → ℕ) (x : ℕ) :
    0 ≤ t.physical b j address x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ hi =>
    t.increment_nonneg hj (mem_filter.mp hi).1)

theorem physical_mean {b j : ℕ} (hj : j < 8980) (address : ℕ → ℕ)
    (ha : ∀ i ∈ t.nodes (j+1), address i < 3^b) :
    Ray.normalizedMean b (t.physical b j address) = t.records.delta j := by
  rw [t.delta hj,Ray.normalizedMean,← sum_fiberwise_of_maps_to
    (t:=range (3^b)) (s:=t.nodes (j+1)) (g:=address) (fun i hi => mem_range.mpr (ha i hi))]
  refine sum_congr rfl ?_
  intro x _
  rw [physical,mul_div_cancel_left₀ _ (by positivity)]

#print axioms physical_mean

/-- The two numerical premises per prefix can be supplied by either the
ordinary finite table, or the table carrying a credit state. -/
structure Allowed (p : ℕ → ℝ) : Prop where
  positive : ∀ d < 3, 0 < p d
  moment : (∑ d ∈ range 3, p d^16) ≤ 3

def rotate (p : ℕ → ℝ) (carry date d : ℕ) := p ((carry+2^date*d)%3)

theorem Allowed.rotate {p : ℕ → ℝ} (h : Allowed p) (carry date : ℕ) :
    Allowed (Trace.rotate p carry date) := by
  refine ⟨fun d _ => h.positive _ (Nat.mod_lt _ (by decide)),?_⟩
  exact fresh p carry date h.moment

theorem unrestricted {c : Profile.Config} {U : ℕ → ℕ} {a α : ℝ} {x : ℕ}
    (hc : Profile.Checked c U) (hr : Profile.Rate c a α) (hu : x%3 ≠ 0) :
    Allowed (Ray.profileLift c a α U x) := by
  refine ⟨?_,Profile.moment hr hc hu⟩
  intro d _
  have hd : (x+3*c.n*d)%3 ≠ 0 := by rw [Nat.mul_assoc];omega
  exact div_pos (mul_pos (e_pos _) (Profile.profile_pos hr hc hu))
    (Profile.point hc hr hd).1

def creditLift (W : ℕ → ℕ → ℕ) (x j d : ℕ) :=
  e Profile.Credit.a * Profile.Credit.V W x j /
    Profile.Credit.L W (x+3*Profile.Credit.n*d) j

theorem credit {W : ℕ → ℕ → ℕ} {x j : ℕ} (hw : Profile.Credit.Rows W)
    (hu : x%3 ≠ 0) (hj : j ≤ 11) : Allowed (creditLift W x j) := by
  refine ⟨?_,Profile.Credit.moment hw hu hj⟩
  intro d _
  have hd : (x+3*Profile.Credit.n*d)%3 ≠ 0 := by rw [Nat.mul_assoc];omega
  have hp : 0 < Profile.Credit.V W x j := by
    linarith only [(Profile.Credit.cap hw hu hj).1]
  exact div_pos (mul_pos (e_pos _) hp) (Profile.Credit.individual hw hd hj).1

#print axioms Allowed.rotate
#print axioms unrestricted
#print axioms credit

end Trace

end
end CollatzLocal.Narrow.DensityRoute.Port.Source
end
