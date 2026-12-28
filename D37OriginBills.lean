module
public import D37OriginFlow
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

variable {θ : ℝ} {x y n j : ℕ}

def coord (θ : ℝ) (j : ℕ) := (Ray.D (21+j) 0:ℝ)*θ

theorem coord_step (θ : ℝ) (j : ℕ) : coord θ (j+1) = coord θ j * 3 := by
  unfold coord Ray.D
  rw [← Nat.add_assoc,pow_succ]
  push_cast
  ring

theorem coord_one (θ : ℝ) : coord θ 1 = lowMark θ := coord_step θ 0

theorem coord_mono (hp : 0 ≤ θ) : Monotone (coord θ) := by
  refine monotone_nat_of_le_succ ?_
  intro i
  rw [coord_step]
  exact le_mul_of_one_le_right (by unfold coord;positivity) (by norm_num)

theorem horizon_bound (θ : ℝ) (x : ℕ) : horizon θ x ≤ 8980 :=
  Finset.sup_le (fun _ h => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1))

theorem high_coord (hθ : 1 ≤ θ) (hx : x < top) (h : coord θ j ≤ x) :
    j ≤ 8980 := by
  by_contra! he
  have hu := (coord_mono (zero_le_one.trans hθ) (show 8981 ≤ j from he)).trans h
  have h₁ : (top:ℝ) ≤ Ray.D (21+8981) 0 := by
    exact_mod_cast (by unfold top Ray.D;decide +kernel : top ≤ Ray.D (21+8981) 0)
  have h₂ := h₁.trans (le_mul_of_one_le_right (by positivity) hθ)
  exact (not_lt_of_ge (h₂.trans hu)) (by exact_mod_cast hx)

theorem horizon_test (hθ : 1 ≤ θ) (hx : x < top) (hj : 0 < j) :
    j ≤ horizon θ x ↔ coord θ j ≤ x := by
  constructor
  · intro h
    let s := (range 8981).filter (fun i => coord θ i ≤ x)
    have hn : s.Nonempty := by
      by_contra! hs
      change j ≤ s.sup id at h
      rw [hs,sup_empty] at h
      exact (not_lt_of_ge h) hj
    have hh : horizon θ x ∈ s := by
      change s.sup id ∈ s
      obtain ⟨a,ha,he⟩ := sup_mem_of_nonempty (s:=s) (f:=id) hn
      change a=s.sup id at he
      exact he ▸ ha
    exact (coord_mono (zero_le_one.trans hθ) h).trans (mem_filter.mp hh).2
  · intro h
    have hl := high_coord hθ hx h
    exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),h⟩)

theorem Live.horizon_eq (ht : 1 ≤ θ) (h : Live θ n x) :
    left θ x + 1 = horizon θ x :=
  Nat.sub_add_cancel ((horizon_test ht h.spec.2.1.2 (by decide : 0<1)).mpr
    ((coord_one θ).trans_le h.spec.2.1.1))

theorem difference_incident (ht : 1 ≤ θ) (hy : y < top) (hx : collatzAccel y < top)
    (hl : left θ (collatzAccel y) ≤ j) (hu : j < horizon θ y) :
    Ray.Incident (PhysicalProof.depth j) y θ := by
  have h₁ := (horizon_test ht hy (j:=j+1) (by omega)).mp hu
  have h₂ : (collatzAccel y:ℝ) < coord θ (j+1+1) := by
    by_contra! h
    have h' := (horizon_test ht hx (j:=j+1+1) (by omega)).mpr h
    unfold left at hl
    omega
  rw [coord_step θ (j+1)] at h₂
  exact ⟨h₁,h₂⟩

namespace Kernel
variable (k : Kernel)

def delta (i y j : ℕ) : ℝ := k.G i y j-k.G i y (j+1)
def ticks (i y : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ range 8980, if Ray.Incident (PhysicalProof.depth j) y θ then k.delta i y j else 0

theorem monotone_G (i : ℕ) (ho : Odd y) (hu : y%3 ≠ 0) : Antitone (k.G i y) :=
  antitone_nat_of_succ_le (fun j => k.decrease ho hu i j zero_le_one)

theorem delta_nn (i j : ℕ) (ho : Odd y) (hu : y%3 ≠ 0) : 0 ≤ k.delta i y j :=
  sub_nonneg.mpr (k.decrease ho hu i j zero_le_one)

theorem tick_bound (i : ℕ) (ht : 1 ≤ θ) (hy : y < top) (hx : collatzAccel y < top)
    (ho : Odd y) (hu : y%3 ≠ 0) :
    k.G i y (left θ (collatzAccel y)) ≤ k.G i y (horizon θ y) + k.ticks i y θ := by
  let f := fun j : ℕ => if Ray.Incident (PhysicalProof.depth j) y θ then k.delta i y j else 0
  have hf (j : ℕ) : 0 ≤ f j := by
    unfold f;split
    · exact k.delta_nn i j ho hu
    · exact le_rfl
  have h (n : ℕ) (hn : n ≤ horizon θ y) :
      k.G i y (left θ (collatzAccel y)) ≤ k.G i y n + ∑ j ∈ range n, f j := by
    induction n with
    | zero =>
      rw [sum_range_zero,add_zero]
      exact k.monotone_G i ho hu (Nat.zero_le _)
    | succ n ih =>
      by_cases h' : left θ (collatzAccel y) ≤ n
      · have he : f n = k.G i y n-k.G i y (n+1) :=
          ite_eq_left (difference_incident ht hy hx h' hn)
        rw [sum_range_succ,he]
        linarith only [ih (by omega)]
      · exact (k.monotone_G i ho hu (show n+1 ≤ left θ (collatzAccel y) by omega)).trans
          (le_add_of_nonneg_right (sum_nonneg (fun j _ => hf j)))
  exact (h _ le_rfl).trans (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (range_mono (horizon_bound _ _))
      (fun j _ _ => hf j)))

theorem G_zero (i y : ℕ) : k.G i y 0 = k.v i y := by
  rw [G,potential,min_self,mul_one]

end Kernel

theorem baseDate_le (hn : 0<n) : baseDate n ≤ n := by unfold baseDate;split_ifs <;> omega
theorem baseDate_pos (n : ℕ) : 0 < baseDate n := by unfold baseDate;split_ifs <;> decide

theorem root_live (h : Live θ n x) : Live θ (baseDate n) (rootAt n x) := by
  have hn := baseDate_le h.spec.1
  have hp := baseDate_pos n
  have h' := h.earlier (index n) (by unfold index;omega)
  rw [show n-index n=baseDate n by unfold index;omega] at h'
  exact h'

theorem bits_le {d : ℕ} (h : 2^d ≤ x) : (d:ℝ) ≤ bits x := by
  have hx := (Nat.two_pow_pos _).trans_le h
  have he : e d ≤ e (bits x) := by rw [e_nat,e_bits hx];exact_mod_cast h
  by_contra! hn
  exact (not_lt_of_ge he) (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hn)

theorem price_cap (h : Live θ n x) : price n x ≤ e (-(phase n).B) := by
  have h₁ : 0 ≤ (phase n).κ ∧ 0 ≤ (phase n).r := by
    unfold phase;split_ifs <;> norm_num [first,second,third,primaryRow,κ₀]
  have h₂ : 0 ≤ bits (rootAt n x) := by
    have hr : 2^0 ≤ rootAt n x := (root_live h).spec.2.2.1.pos
    simpa only [Nat.cast_zero] using bits_le hr
  apply e_mono
  linarith only [mul_nonneg h₁.1 (Nat.cast_nonneg (α:=ℝ) (index n)),mul_nonneg h₁.2 h₂]

#print axioms horizon_test
#print axioms Kernel.tick_bound
#print axioms price_cap


variable {θ : ℝ} {x y n : ℕ}

def changeAt (n : ℕ) : Prop := n=44346 ∨ n=74727 ∨ n=99308

theorem regular (hn : ¬ changeAt (n+1)) :
    phase (n+1)=phase n ∧ baseDate (n+1)=baseDate n := by
  unfold changeAt at hn
  constructor
  · unfold phase;split_ifs <;> first | rfl | omega
  · unfold baseDate;split_ifs <;> omega

theorem index_add (hp : 0<n) (hn : ¬ changeAt (n+1)) : index (n+1)=index n+1 := by
  have h₀ := baseDate_le hp
  unfold index
  rw [(regular hn).2]
  omega

theorem price_add (y : ℕ) (hp : 0<n) (hn : ¬ changeAt (n+1)) :
    price (n+1) y = price n (collatzAccel y)/e (phase n).κ := by
  rw [price,price,rootAt,rootAt,(regular hn).1,index_add hp hn,Function.iterate_succ_apply,
    Nat.cast_add,Nat.cast_one,div_eq_mul_inv,← e_neg,← e_add]
  congr 1
  ring

def rate (n y : ℕ) : ℝ :=
  if n<44346 then price n y else e (-(phase n).B)

theorem rate_cap (h : Live θ n y) : price n y ≤ rate n y := by
  unfold rate
  split
  · exact le_rfl
  · exact price_cap h

theorem first_rate (hn : n<44346) (hp : 0<n) (y : ℕ) :
    rate n y = e (-κ₀*((n:ℝ)-1)) := by
  rw [rate,ite_eq_left hn,price,phase,ite_eq_left hn,index,baseDate,ite_eq_left hn,
    Nat.cast_sub hp,Nat.cast_one]
  simp only [primaryRow,zero_mul,sub_zero,neg_zero,zero_sub,neg_mul]

theorem unit_mod {y : ℕ} (hu : y%3≠0) : y%3^21%3 ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 3∣3^21)]
  exact hu

theorem tiny_top : 2^144 ≤ top := by
  exact Nat.pow_le_pow_right (by decide) (by decide : 144 ≤ 14233)

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

include t in
theorem primary_mod (hy : y%3 ≠ 0) :
    Ray.primaryValue U y = Ray.primaryValue U (y%3^21) := by
  have h := Profile.lift_profile (s:=19/20) t.primary (unit_mod hy) (y/3^21)
  rw [show 3*Profile.primary.n=3^21 by decide,Nat.mod_add_div] at h
  exact h

include t in
theorem first_positive (hs : 0 < signed U θ y) :
    Live θ 1 y ∧ (collatzAccel y:ℝ) < lowMark θ := by
  have hp : 0 ≤ Ray.primaryValue U (y%3^21)*Ray.r y :=
    mul_nonneg ((Profile.gate t.primary).nonneg _)
      (by unfold Ray.r;positivity)
  rw [signed] at hs
  split at hs
  · rename_i ht
    have hu : y%3 ≠ 0 := by
      intro hu
      have hm : y%3^21%3=0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3∣3^21),hu]
      have h₁ : Ray.primaryValue U (y%3^21)=0 := (Profile.gate t.primary).zero _ hm
      rw [h₁,zero_mul] at hs
      exact (lt_irrefl _ hs)
    rw [Ray.signedAt] at hs
    split at hs
    · rename_i ho
      change 0 < Ray.primaryValue U (y%3^21) *
        (Ray.r y * ((if lowMark θ ≤ y then 1 else 0) -
           (if lowMark θ ≤ collatzAccel y then 1 else 0))) at hs
      split_ifs at hs with h₁ h₂
      · linarith only [hs]
      · have hl := not_le.mp h₂
        exact ⟨.seed ⟨h₁,ht.trans_le tiny_top⟩ ho hu hl,hl⟩
      · linarith only [hs,hp]
      · linarith only [hs]
    · rw [mul_zero] at hs;exact (lt_irrefl _ hs).elim
  · exact (lt_irrefl _ hs).elim

include t in
theorem first_signed_le (hy : Live θ 1 y) :
    signed U θ y ≤ (y:ℝ)^(c₀-1) * Ray.primaryValue U y := by
  have ho := hy.spec.2.2.1
  have hu := hy.spec.2.2.2.1
  have hx := hy.ends
  change (collatzAccel y:ℝ) < lowMark θ at hx
  have hu' : 0 ≤ Ray.primaryValue U y := (Profile.gate t.primary).nonneg y
  rw [signed]
  split
  · have hh := hy.spec.2.1.1
    unfold lowMark at hh hx
    rw [← t.primary_mod hu,Ray.signedAt,ite_eq_left ho,
      ite_eq_left hh,ite_eq_right hx.not_ge,sub_zero,mul_one,mul_comm]
    exact le_rfl
  · exact mul_nonneg (by positivity) hu'

include t in
theorem low_signed (hθ : 1 ≤ θ ∧ θ ≤ 3) (hl : (y:ℝ)<lowMark θ)
    (hh : lowMark θ ≤ collatzAccel y) (ho : Odd y) (hu : y%3≠0) :
    signed U θ y = -((y:ℝ)^(c₀-1) * Ray.primaryValue U y) := by
  have hy : (y:ℝ)<2^144 := (hl.trans_le (lowMark_bounds hθ).2).trans (by norm_num)
  unfold lowMark at hl hh
  rw [signed,ite_eq_left (by exact_mod_cast hy : y < 2^144),
      ← t.primary_mod hu,Ray.signedAt,ite_eq_left ho,
      ite_eq_right hl.not_ge,ite_eq_left hh,Ray.r]
  ring

theorem policy_add (hn : ¬ changeAt (n+1)) : t.policy (n+1) = t.policy n := by
  have h₁ := (regular hn).1
  unfold changeAt at hn
  have h₂ : decide (99308 ≤ n+1) = decide (99308 ≤ n) := by
    by_cases hl : 99308 ≤ n
    · simp [hl,show 99308 ≤ n+1 by omega]
    · simp [hl,show ¬99308 ≤ n+1 by omega]
  have h₃ : t.profile (n+1)=t.profile n := by
    funext x j
    unfold profile
    split_ifs <;> first | rfl | omega
  simp only [policy,h₁,h₂,h₃]

theorem due_eq (ht : 1 ≤ θ) (h : Live θ n y) :
    t.due θ y = price n y*(y:ℝ)^((phase n).c-1) *
      (t.policy n).G (index n) y (horizon θ y) := by
  simp only [due,h.date_eq,ite_eq_left h.spec.1,Kernel.due,h.horizon_eq ht]
  rw [show -(t.policy n).a = (phase n).c-1 by change -(1-(phase n).c)=_;ring]

theorem due_nn (θ : ℝ) (y : ℕ) : 0 ≤ t.due θ y := by
  simp only [due]
  split
  · rename_i hd
    have hh := (live_date hd).spec
    exact mul_nonneg (mul_nonneg (e_pos _).le (by positivity))
      ((t.policy _).G_bounds _ _ hh.2.2.1 hh.2.2.2.1).1
  · exact le_rfl

theorem arrival_eq (he : eligible θ (collatzAccel y) y)
    (hp : date θ (collatzAccel y)=n) :
    t.received θ y =
      price n (collatzAccel y)/e (phase n).κ*(y:ℝ)^((phase n).c-1)*
        (t.policy n).G (index n+1) y (left θ (collatzAccel y)) := by
  simp only [received,ite_eq_left he,hp,sent,Kernel.cash]
  rw [show -(t.policy n).a=(phase n).c-1 by change -(1-(phase n).c)=_;ring]
  rfl

def trit (θ : ℝ) (n y : ℕ) := rate n y * (y:ℝ)^((phase n).c-1) *
  (t.policy n).ticks (index n) y θ

theorem trit_nn (h : Live θ n y) : 0 ≤ t.trit θ n y := by
  have hp : 0 ≤ rate n y := (e_pos _).le.trans (rate_cap h)
  refine mul_nonneg (mul_nonneg hp (by positivity)) (sum_nonneg ?_)
  intro j _
  split
  · exact (t.policy n).delta_nn _ _ h.spec.2.2.1 h.spec.2.2.2.1
  · exact le_rfl

theorem step_budget (ht : 1 ≤ θ) (h : Live θ n y) (hx : collatzAccel y < top)
    (hi : signed U θ y + t.internal θ y ≤
        price n y * (y:ℝ)^((phase n).c-1) *
        (t.policy n).G (index n) y (left θ (collatzAccel y))) :
    t.loss θ y ≤ t.trit θ n y := by
  rw [loss,t.due_eq ht h]
  refine max_le (t.trit_nn h) ?_
  have hp : 0 ≤ price n y * (y:ℝ)^((phase n).c-1) :=
    mul_nonneg (e_pos _).le (by positivity)
  have hd : 0 ≤ (t.policy n).ticks (index n) y θ := by
    refine sum_nonneg ?_
    intro j _
    split
    · exact (t.policy n).delta_nn _ _ h.spec.2.2.1 h.spec.2.2.2.1
    · exact le_rfl
  have he := hi.trans (mul_le_mul_of_nonneg_left
    ((t.policy n).tick_bound _ ht h.spec.2.1.2 hx h.spec.2.2.1 h.spec.2.2.2.1) hp)
  rw [mul_add] at he
  unfold trit
  have hp' := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) y) ((phase n).c-1)
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rate_cap h) hp') hd
  rw [sub_le_iff_le_add]
  exact he.trans ((add_le_add le_rfl hm).trans_eq (add_comm _ _))

theorem seed_bill (hθ : 1 ≤ θ ∧ θ ≤ 3) (hs : 0 < signed U θ y) :
    t.loss θ y ≤ t.trit θ 1 y := by
  obtain ⟨hh,hx⟩ := t.first_positive hs
  have hl : collatzAccel y < 3^23 := by exact_mod_cast hx.trans_le (lowMark_bounds hθ).2
  have h₁ : ¬ eligible θ (collatzAccel y) y :=
    fun he => (not_lt_of_ge (eligible_parent he).1.spec.2.1.1) hx
  have h₂ : left θ (collatzAccel y) = 0 := by
    have h₃ := (horizon_test hθ.1 (hl.trans low_top) (j:=1) (by decide)).not.mpr
      (not_le.mpr (show (collatzAccel y:ℝ)<coord θ 1 by rw [coord_one];exact hx))
    unfold left;omega
  refine t.step_budget hθ.1 hh (hl.trans low_top) ?_
  have hv : (t.policy 1).v (index 1) y=Ray.primaryValue U y := by rfl
  have hc : price 1 y = 1 := by
    unfold price
    have h₀ : phase 1=primaryRow := by rfl
    rw [h₀]
    norm_num [primaryRow,index,baseDate,e]
  have hz : t.internal θ y=0 := by simp [internal,received,h₁]
  rw [hz,add_zero,h₂,Kernel.G_zero,hv,hc,one_mul]
  exact t.first_signed_le hh

theorem regular_bill (ht : 1 ≤ θ) (he : eligible θ (collatzAccel y) y)
    (hn : date θ (collatzAccel y) = n) (hn' : ¬changeAt (n+1))
    (hi : inside θ y) : t.loss θ y ≤ t.trit θ (n+1) y := by
  have hl := (eligible_parent he).1
  have h₁ := he.2.2
  rw [hn] at hl h₁
  have hk : saved (n+1) y := by 
    unfold changeAt at hn'
    unfold saved
    exact ⟨fun h => (hn' (Or.inl h)).elim,fun h => (hn' (Or.inr (Or.inl h))).elim,
      fun h => (hn' (Or.inr (Or.inr h))).elim⟩
  have hh := Live.child hl h₁ hi hk
  have hs : signed U θ y ≤ 0 := by
    by_contra! hp
    exact (not_lt_of_ge hl.spec.2.1.1) (t.first_positive hp).2
  have hz : t.internal θ y=t.received θ y := ite_eq_right (fun hb => hi.2.not_ge hb.1)
  refine t.step_budget ht hh hl.spec.2.1.2 ?_
  rw [hz,t.arrival_eq he hn,t.policy_add hn',(regular hn').1,price_add y hl.spec.1 hn',
    index_add hl.spec.1 hn']
  exact add_le_of_nonpos_left hs

end Tables

#print axioms Tables.seed_bill
#print axioms Tables.regular_bill

variable {θ : ℝ} {y n : ℕ}

theorem prices (n : ℕ) :
    0 ≤ (phase n).κ ∧ 0 ≤ (phase n).r ∧ 0 ≤ (phase n).B := by
  unfold phase;split_ifs <;> norm_num [primaryRow,κ₀,first,second,third]

theorem continuation (h : Live θ n y) :
    price n y / e (phase n).κ ≤ e (-(phase n).B) := by
  have hp : 1 ≤ e (phase n).κ := by
    simpa [e] using e_mono (prices n).1
  exact (div_le_self (e_pos _).le hp).trans (price_cap h)

theorem tier (hn : changeAt (n+1)) :
    (phase (n+1)).prev = (phase n).c ∧
    index (n+1) = 0 ∧
    (phase (n+1)).b = (phase n).B + (phase n).κ*((index n:ℝ)+1) +
      (phase n).r*(phase n).t := by
  have hc : n=44345 ∨ n=74726 ∨ n=99307 := by unfold changeAt at hn;omega
  rcases hc with rfl|rfl|rfl <;>
    norm_num [phase,index,baseDate,primaryRow,c₀,κ₀,first,second,third]

theorem price_boundary (h : Live θ n y) (hc : changeAt (n+1)) :
    price n y/e (phase n).κ ≤ e (-(phase (n+1)).b) := by
  have h₁ : (phase n).t ≤ bits (rootAt n y) := by
    have hh := root_live h
    have hs := hh.spec.2.2.2.2
    have hn : n=44345 ∨ n=74726 ∨ n=99307 := by unfold changeAt at hc;omega
    rcases hn with rfl|rfl|rfl
    · exact_mod_cast (bits_le (show 2^0 ≤ rootAt 44345 y from hh.spec.2.2.1.pos))
    · have hb := bits_le (hs.1 rfl)
      norm_num [phase,first] at hb ⊢
      exact hb
    · have hb := bits_le (hs.2.1 rfl)
      norm_num [phase,second] at hb ⊢
      exact hb
  rw [price,div_eq_mul_inv,← e_neg,← e_add,(tier hc).2.2]
  exact e_mono (by linarith only [mul_le_mul_of_nonneg_left h₁ (prices n).2.1])

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

/-- The displayed upper cost of a site received from stage n. -/
def full (n y : ℕ) :=
  price n (collatzAccel y)/e (phase n).κ * (y:ℝ)^((phase n).c-1)

theorem full_nn (n y : ℕ) : 0 ≤ full n y :=
  mul_nonneg (div_nonneg (e_pos _).le (e_pos _).le) (by positivity)

theorem received_full (he : eligible θ (collatzAccel y) y)
    (hn : date θ (collatzAccel y)=n) :
    t.received θ y ≤ full n y*(t.policy n).v (index n+1) y := by
  rw [t.arrival_eq he hn]
  exact mul_le_mul_of_nonneg_left
    ((t.policy n).G_bounds _ _ he.2.2.1 he.2.2.2.1).2 (full_nn _ _)

theorem incoming_le (he : eligible θ (collatzAccel y) y)
    (hn : date θ (collatzAccel y)=n) :
    t.received θ y ≤ full n y :=
  (t.received_full he hn).trans (mul_le_of_le_one_right (full_nn _ _)
    ((t.policy n).v_ok he.2.2.2.1 _).2)

theorem pay_le (he : eligible θ (collatzAccel y) y) :
    t.loss θ y ≤ t.received θ y := by
  have hs : signed U θ y ≤ 0 := by
    by_contra! hp
    exact (not_lt_of_ge (eligible_parent he).1.spec.2.1.1) (t.first_positive hp).2
  have hi : t.internal θ y ≤ t.received θ y := by
    unfold internal
    split
    · exact t.received_nn θ y
    · exact le_rfl
  exact max_le (t.received_nn _ _) (by linarith only [hs,hi,t.due_nn θ y])

theorem expired (hs : signed U θ y ≤ 0) (hi : t.internal θ y=0) :
    t.loss θ y ≤ 0 :=
  max_le le_rfl (by linarith only [hs,hi,t.due_nn θ y])

theorem low_free (ht : 1 ≤ θ ∧ θ ≤ 3) (he : eligible θ (collatzAccel y) y)
    (hl : (y:ℝ) < lowMark θ) (hn : date θ (collatzAccel y)<44346) :
    t.loss θ y ≤ 0 := by
  let n := date θ (collatzAccel y)
  change n<44346 at hn
  have hs := t.low_signed ht hl (eligible_parent he).1.spec.2.1.1 he.2.2.1 he.2.2.2.1
  have hv : (t.policy n).v (index n+1) y = Ray.primaryValue U y := by
    unfold Kernel.v policy profile
    simp only [ite_eq_left hn]
  have hp : price n (collatzAccel y)/e (phase n).κ ≤ 1 := by
    refine (continuation (eligible_parent he).1).trans ?_
    change e (-(phase n).B) ≤ 1
    rw [phase,ite_eq_left hn]
    norm_num [primaryRow,e]
  have hw : full n y ≤ (y:ℝ)^(c₀-1) := by
    refine le_trans (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (y:ℝ)^((phase n).c-1))) ?_
    rw [one_mul,phase,ite_eq_left hn]
    exact le_rfl
  have hr := t.received_full he (show date θ (collatzAccel y)=n from rfl)
  rw [hv] at hr
  have hu : 0 ≤ Ray.primaryValue U y := (Profile.gate t.primary).nonneg _
  have hi : t.internal θ y = t.received θ y := by
    apply ite_eq_right
    intro h
    have h' : y < 3^23 := by exact_mod_cast hl.trans_le (lowMark_bounds ht).2
    exact (not_lt_of_ge h.1) (h'.trans low_top)
  rw [loss,hs,hi]
  exact max_le le_rfl (by linarith only [hr,mul_le_mul_of_nonneg_right hw hu,t.due_nn θ y])

theorem switch_cap (he : eligible θ (collatzAccel y) y) (hn : date θ (collatzAccel y)=n)
    (hc : changeAt (n+1)) :
    t.received θ y ≤
      e (-(phase (n+1)).b)*(y:ℝ)^((phase (n+1)).prev-1)*(t.policy n).v (index n+1) y := by
  have hp := (eligible_parent he).1
  rw [hn] at hp
  rw [(tier hc).1]
  refine (t.received_full he hn).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_boundary hp hc) (by positivity))
    ((t.policy n).v_ok he.2.2.2.1 _).1.le

end Tables

#print axioms price_boundary
#print axioms Tables.low_free
#print axioms Tables.switch_cap

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
