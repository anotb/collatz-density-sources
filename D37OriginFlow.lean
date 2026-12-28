module
public import D37OriginKernel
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

namespace Kernel
variable (k : Kernel) {j x y : ℕ}

/-- The payment is calculated at each individual child with its actual
halving count. A one-step path decomposition suffices. -/
def cash (paid : ℝ) (j n y : ℕ) :=
  paid/e k.κ * (y:ℝ)^(-k.a) * k.G (j+1) y n

def due (paid : ℝ) (j n x : ℕ) :=
  paid * (x:ℝ)^(-k.a) * k.G j x (n+1)

theorem G_bounds (j n : ℕ) (ho : Odd y) (hu : y%3≠0) :
    0 ≤ k.G j y n ∧ k.G j y n ≤ k.v j y := by
  simpa only [G,min_self,mul_one] using k.potential_bounds ho hu j n zero_le_one

theorem cash_nn {paid : ℝ} (hp : 0 ≤ paid) (n : ℕ) (hy : y ∈ k.children j x) :
    0 ≤ k.cash paid j n y := by
  obtain ⟨⟨ho,hu,-⟩,-⟩ := k.mem.mp hy
  exact mul_nonneg (mul_nonneg (div_nonneg hp (e_pos _).le) (by positivity))
    (k.G_bounds _ _ ho hu).1

def normChild (j n y : ℕ) := k.G (j+1) y n / k.v (j+1) y

theorem normChild_nn (n : ℕ) (hy : y ∈ k.children j x) : 0 ≤ k.normChild j n y := by
  obtain ⟨⟨ho,hu,-⟩,-⟩ := k.mem.mp hy
  exact div_nonneg (k.G_bounds _ _ ho hu).1 (k.v_ok hu _).1.le

theorem pointwise {paid : ℝ} (hp : 0 ≤ paid) (ho : Odd x) (hu : x%3≠0)
    (n : ℕ) (hy : y ∈ k.children j x) :
    paid * (x:ℝ)^(-k.a) * (k.w y / e k.κ * k.potential (j+1) y n (k.nextCap j x 1)) ≤
    paid * (x:ℝ)^(-k.a) * k.v j x * (k.w y * k.v (j+1) y / k.L j x) *
      min 1 (k.L j x/(e k.κ*k.v j x)*k.normChild j n y) := by
  obtain ⟨⟨ho',hu',-⟩,-⟩ := k.mem.mp hy
  have hv := (k.v_ok hu j).1
  have hv' := (k.v_ok hu' (j+1)).1
  have hl := k.L_pos ho hu j
  have he := e_pos k.κ
  have hw := k.w_pos y
  have hx : 0 ≤ (x:ℝ)^(-k.a) := by positivity
  have ht := k.cap_pos ho hu j zero_le_one
  have h₁ := (k.potential_bounds ho' hu' (j+1) n ht).2.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hv'.le)
  have h₂ := k.any_cap ho' hu' (j+1) n (k.nextCap j x 1)
  have hm : 0 ≤ paid * (x:ℝ)^(-k.a) * k.v j x * (k.w y * k.v (j+1) y / k.L j x) :=
    by positivity
  have hf : 0 ≤ paid * (x:ℝ)^(-k.a) * (k.w y / e k.κ) := by positivity
  rw [mul_min_of_nonneg _ _ hm,← mul_assoc]
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left h₁ hf).trans_eq ?_
    rw [nextCap,min_self,mul_one,mul_one]
    field_simp
  · refine (mul_le_mul_of_nonneg_left h₂ hf).trans_eq ?_
    unfold normChild
    field_simp

def dispatch {paid out : ℝ} (hp : 0 ≤ paid) (ho : Odd x) (hu : x%3≠0)
    (j n : ℕ) (hout : ∑ y ∈ k.children j x, k.cash paid j n y ≤ out) :
    Dispatch (k.due paid j n x) out := by
  let f := fun y (_ : ℕ) (m : ℕ) =>
    if m=0 then (1:ℝ) else k.L j x/(e k.κ*k.v j x)*k.normChild j n y
  let g := fun y (_ _ : ℕ) => k.normChild j n y
  refine ⟨k.children j x,{0},x,k.a,k.v j x,k.κ,paid,k.L j x,0,Ray.valuation,
    (fun y => (y:ℝ)),k.v (j+1),(fun _ _ => 1),f,g,
    by exact_mod_cast ho.pos,k.ap,(k.v_ok hu j).1,k.L_pos ho hu j,hp,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    have he := (k.mem.mp hy).2
    rw [← he]
    have hz : 3*y+1=2^(Ray.valuation y)*collatzAccel y := (two_pow_mul_collatzAccel y).symm
    exact_mod_cast hz
  · intro y hy
    obtain ⟨⟨ho',hu',-⟩,-⟩ := k.mem.mp hy
    exact ⟨by exact_mod_cast ho'.pos,(k.v_ok hu' _).1.le⟩
  · exact fun _ _ _ _ => zero_le_one
  · intro y _ i _ m _
    simp [f,g]
  · intro y hy
    simp only [sum_singleton,one_mul,Clipped.clip,g]
    exact k.normChild_nn n hy
  · rw [due,G,potential,mul_sum]
    refine sum_le_sum ?_
    intro y hy
    simp only [sum_singleton,one_mul,Clipped.clip,f,ite_true,
      show (0:ℕ)+1≠0 by decide,ite_false]
    exact k.pointwise hp ho hu n hy
  · refine le_trans (le_of_eq ?_) hout
    apply sum_congr rfl
    intro y hy
    have hv := (k.v_ok (k.mem.mp hy).1.2.1 (j+1)).1
    simp only [sum_singleton,one_mul,Clipped.clip,g,normChild,cash]
    rw [mul_assoc,mul_div_cancel₀ _ hv.ne']

end Kernel

/-- An absorbed terminal has no further demand. -/
def inactive {out : ℝ} (h : 0 ≤ out) : Dispatch 0 out :=
  ⟨∅,∅,1,0,1,0,0,1,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,
    fun _ _ _ => 0,fun _ _ _ => 0,zero_lt_one,le_rfl,zero_lt_one,zero_lt_one,
    le_rfl,by simp,by simp,by simp,by simp,by simp,by simp,by simpa only [sum_empty] using h⟩

#print axioms Kernel.dispatch
#print axioms inactive

/-- The first (unlabelled) profile written in the same coordinates as
the three later rows. Only its c, r, κ and B fields are used. -/
def primaryRow : Row := ⟨c₀,c₀,α₀,κ₀,0,0,0,0,0,p₀⟩

def phase (n : ℕ) : Row :=
  if n < 44346 then primaryRow else if n < 74727 then first
  else if n < 99308 then second else third

def baseDate (n : ℕ) : ℕ :=
  if n < 44346 then 1 else if n < 74727 then 44346
  else if n < 99308 then 74727 else 99308

def index (n : ℕ) := n-baseDate n
def rootAt (n x : ℕ) := collatzAccel^[index n] x
def bits (x : ℕ) := Real.log x/Real.log 2

theorem e_bits {x : ℕ} (hx : 0<x) : e (bits x) = (x:ℝ) := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  rw [bits,e,Real.rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ h₂.ne',
    Real.exp_log (by exact_mod_cast hx : 0 < (x:ℝ))]

theorem bits_lt {x n : ℕ} (hx : 0 < x) (hn : x < 2^n) : bits x < n := by
  by_contra! h
  have h₀ := e_mono h
  rw [e_bits hx,e_nat] at h₀
  exact (not_lt_of_ge h₀) (by exact_mod_cast hn)

theorem power_weight {x : ℕ} (hx : 0 < x) (c : ℝ) :
    (x:ℝ)^(-(1-c)) = e (c*bits x)/x := by
  have hp : 0 < (x:ℝ) := by exact_mod_cast hx
  rw [show -(1-c) = c-1 by ring,Real.rpow_sub_one hp.ne',mul_comm c]
  congr 1
  rw [e,Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  exact congrArg (fun z : ℝ => z^c) (e_bits hx).symm

def price (n x : ℕ) : ℝ :=
  e (-(phase n).B-(phase n).κ*index n-(phase n).r*bits (rootAt n x))

def mature (n x : ℕ) : Prop :=
  if n<44346 then 0.9473*14233-200 ≤ (n:ℝ)+1
  else (phase n).q*14233 ≤ (phase n).κ*((index n:ℝ)+1)+(phase n).r*bits (rootAt n x)

structure Tables (U : ℕ → ℕ) where
  A : ℕ → ℕ
  B : ℕ → ℕ
  W : ℕ → ℕ → ℕ
  primary : Profile.Checked Profile.primary U
  next : Profile.Checked Profile.second A
  late : Profile.Checked Profile.third B
  credit : Profile.Credit.Rows W

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

def profile (n x j : ℕ) : ℝ :=
  if n<44346 then Ray.primaryValue U x
  else if n<74727 then Profile.profile Profile.second (189/200) t.A x
  else if n<99308 then Profile.profile Profile.third (469/500) t.B x
  else Profile.Credit.V t.W x j

def policy (n : ℕ) : Kernel where
  a := 1-(phase n).c
  κ := (phase n).κ
  credit := decide (99308 ≤ n)
  V := t.profile n
  ap := by
    unfold phase
    split
    · norm_num [primaryRow,c₀]
    split
    · norm_num [first]
    split
    · norm_num [second]
    · norm_num [third]
  cap := by
    intro x j hu hj
    unfold profile
    split
    · exact ⟨Profile.profile_pos Profile.primaryRate t.primary hu,
        Profile.profile_upper Profile.primaryRate t.primary x⟩
    split
    · exact ⟨Profile.profile_pos Profile.secondRate t.next hu,
        Profile.profile_upper Profile.secondRate t.next x⟩
    split
    · exact ⟨Profile.profile_pos Profile.thirdRate t.late hu,
        Profile.profile_upper Profile.thirdRate t.late x⟩
    · have h := Profile.Credit.cap t.credit hu hj
      constructor <;> linarith only [h.1,h.2]

theorem active_edge (n y : ℕ) : (t.policy n).accepts (index n) y ↔ Edge n y := by
  unfold Kernel.accepts policy Edge
  simp only [decide_eq_true_eq]
  by_cases hn : 99308 ≤ n
  · have he : index n=n-99308 := by unfold index baseDate;split_ifs <;> omega
    rw [he]
  · simp [hn]

def sent (n x h y : ℕ) : ℝ :=
  (t.policy n).cash (price n x) (index n) h y

theorem sent_exact {y : ℕ} (hy : 0 < y) (n x h : ℕ) :
    t.sent n x h y =
    e ((phase n).c*bits y-(phase n).B-(phase n).κ*((index n:ℝ)+1)-
      (phase n).r*bits (rootAt n x)) * (t.policy n).G (index n+1) y h / y := by
  unfold sent Kernel.cash price
  change e _ / e (phase n).κ * (y:ℝ)^(-(1-(phase n).c)) * _ = _
  rw [power_weight hy,div_eq_mul_inv,← e_neg,← e_add,← mul_div_assoc,← e_add]
  rw [show -(phase n).B-(phase n).κ*(index n:ℝ)-(phase n).r*bits (rootAt n x)+
      -(phase n).κ+(phase n).c*bits y =
       (phase n).c*bits y-(phase n).B-(phase n).κ*((index n:ℝ)+1)-
        (phase n).r*bits (rootAt n x) by ring]
  ring

theorem discharge {n x y : ℕ} (hn : 0 < n) (hy : y ∈ population)
    (hm : mature n x) (h : ℕ) :
    Discharge y (PhysicalProof.env U y) (t.sent n x h y) := by
  have ho := mem_population.mp hy
  have hl := bits_lt ho.odd.pos ho.height.2
  let u := bits y - 14233
  let f := (t.policy n).G (index n+1) y h
  have hv := (t.policy n).G_bounds (index n+1) h ho.odd ho.unit
  have he : (y:ℝ)/(2:ℝ)^14233=e u := by
    unfold u
    rw [sub_eq_add_neg,e_add,e_neg,e_bits ho.odd.pos]
    have hk := e_nat 14233
    rw [div_eq_mul_inv]
    exact congrArg (fun z => (y:ℝ)*(z:ℝ)⁻¹) hk.symm
  have hu : u ≤ 41 := by
    have h' : bits y < (14274:ℝ) := by exact_mod_cast hl
    unfold u;linarith only [h']
  refine ⟨⟨u,f,he,hu,hv.1,hv.2.trans ((t.policy n).v_ok ho.unit _).2,?_⟩⟩
  have h₀ : 14233+u=bits y := by unfold u;ring
  by_cases hd : n<44346
  · rw [mature,ite_eq_left hd] at hm
    have hv' : (t.policy n).v (index n+1) y = Ray.primaryValue U y := by
      unfold Kernel.v policy profile
      simp only [ite_eq_left hd]
    left
    refine ⟨(n:ℝ)+1,hm,hv.2.trans (hv'.trans_le (le_max_left _ _)),?_⟩
    have hi : (index n:ℝ)+1=n := by
      exact_mod_cast (show index n+1=n by unfold index baseDate;rw [ite_eq_left hd];omega)
    rw [h₀,t.sent_exact ho.odd.pos,hi,phase,ite_eq_left hd]
    simp only [primaryRow,sub_zero,zero_mul,add_sub_cancel_right]
    exact le_rfl
  · rw [mature,ite_eq_right hd] at hm
    right
    refine ⟨phase n,(index n:ℝ)+1,bits (rootAt n x),?_,hm,?_⟩
    · rw [phase,ite_eq_right hd]
      split_ifs <;> simp
    · rw [h₀,t.sent_exact ho.odd.pos]

end Tables

theorem zero_discharge {y : ℕ} {v : ℝ} (hy : y ∈ population) (hv : 0 ≤ v) :
    Discharge y v 0 := by
  have h := mem_population.mp hy
  have h₁ : bits y < 14274 := by exact_mod_cast (bits_lt h.odd.pos h.height.2)
  refine ⟨⟨bits y-14233,0,?_,by linarith only [h₁],le_rfl,zero_le_one,
    Or.inl ⟨14233,by norm_num,hv,by rw [mul_zero,zero_div]⟩⟩⟩
  rw [sub_eq_add_neg,e_add,e_neg,e_bits h.odd.pos,div_eq_mul_inv]
  exact congrArg (fun z => (y:ℝ)*(z:ℝ)⁻¹) (e_nat 14233).symm

#print axioms Tables.active_edge
#print axioms Tables.discharge
#print axioms zero_discharge

def horizon (θ : ℝ) (x : ℕ) : ℕ :=
  ((range 8981).filter (fun i => (Ray.D (21+i) 0:ℝ)*θ ≤ x)).sup id

def left (θ : ℝ) (x : ℕ) := horizon θ x - 1

def booked (θ : ℝ) (y : ℕ) : Prop :=
  top ≤ y ∧ mature (date θ (collatzAccel y)) (collatzAccel y)

def signed (U : ℕ → ℕ) (θ : ℝ) (y : ℕ) :=
  if y < 2^144 then Ray.primaryValue U (y%3^21)*Ray.signedAt 21 y θ else 0

def eligible (θ : ℝ) (x y : ℕ) : Prop :=
  0 < date θ x ∧ collatzAccel y=x ∧ Edge (date θ x) y

theorem eligible_parent {θ : ℝ} {x y : ℕ} (h : eligible θ x y) :
    Live θ (date θ x) x ∧ y < roof := by
  have hx := live_date h.1
  exact ⟨hx,edge_size h.2.2 (h.2.1.trans_lt hx.spec.2.1.2)⟩

theorem eligible_crossing {θ : ℝ} (hθ : 1 ≤ θ ∧ θ ≤ 3) {x y : ℕ}
    (h : eligible θ x y) (hb : booked θ y) : y ∈ population := by
  rcases h with ⟨hd,rfl,he⟩
  exact mem_population.mpr (crossing hθ (live_date hd) he hb.1)

namespace Tables
variable {U : ℕ → ℕ} (t : Tables U)

def received (θ : ℝ) (y : ℕ) :=
  let x := collatzAccel y
  if eligible θ x y then t.sent (date θ x) x (left θ x) y else 0

def internal (θ : ℝ) (y : ℕ) :=
  if booked θ y then (0:ℝ) else t.received θ y

def due (θ : ℝ) (x : ℕ) :=
  let n := date θ x
  if 0<n then (t.policy n).due (price n x) (index n) (left θ x) x else 0

def flow (θ : ℝ) (x y : ℕ) :=
  if collatzAccel y=x then t.internal θ y else 0

def high (θ : ℝ) (x y : ℕ) :=
  if collatzAccel y=x ∧ booked θ y then t.received θ y else 0

def loss (θ : ℝ) (x : ℕ) :=
  max 0 (signed U θ x + t.internal θ x - t.due θ x)

variable {θ : ℝ} {x y : ℕ}

theorem received_nn (θ : ℝ) (y : ℕ) : 0 ≤ t.received θ y := by
  simp only [received]
  split
  · rename_i h
    let n := date θ (collatzAccel y)
    exact (t.policy n).cash_nn (paid:=price n (collatzAccel y)) (e_pos _).le
      (left θ (collatzAccel y)) ((t.policy n).mem.mpr ⟨(t.active_edge _ _).mpr h.2.2,rfl⟩)
  · exact le_rfl

theorem internal_nn (θ : ℝ) (y : ℕ) : 0 ≤ t.internal θ y := by
  unfold internal
  split
  · exact le_rfl
  · exact t.received_nn θ y

theorem high_support (hθ : 1 ≤ θ ∧ θ ≤ 3) {x y : ℕ} (hne : t.high θ x y ≠ 0) :
    y ∈ population := by
  unfold high at hne
  split at hne
  · rename_i h
    simp only [received] at hne
    split at hne
    · rename_i he
      exact eligible_crossing hθ he h.2
    · exact (hne rfl).elim
  · exact (hne rfl).elim

theorem incoming (θ : ℝ) (y : ℕ) :
    (∑ x ∈ range roof, t.flow θ x y) = t.internal θ y := by
  by_cases h : collatzAccel y ∈ range roof
  · rw [sum_eq_single_of_mem _ h]
    · simp [flow]
    · intro x _ hx
      exact ite_eq_right (Ne.symm hx)
  · have h₁ : ¬ eligible θ (collatzAccel y) y :=
      fun he => h (mem_range.mpr ((eligible_parent he).1.spec.2.1.2.trans_le top_roof))
    simp [flow,internal,received,h₁]

theorem budget (θ : ℝ) (x : ℕ) :
    signed U θ x + (∑ i ∈ range roof, t.flow θ i x) ≤ t.due θ x + t.loss θ x := by
  rw [t.incoming,add_comm (t.due θ x),← sub_le_iff_le_add]
  exact le_max_right _ _

theorem outgoing (θ : ℝ) (x y : ℕ) :
    t.flow θ x y + t.high θ x y =
      if eligible θ x y then t.sent (date θ x) x (left θ x) y else 0 := by
  by_cases h : collatzAccel y=x
  · subst x
    by_cases hb : booked θ y <;> simp [flow,high,internal,hb,received]
  · have he : ¬ eligible θ x y := fun he => h he.2.1
    simp [flow,high,h,he]

theorem transfer (hθ : 1 ≤ θ ∧ θ ≤ 3) (x : ℕ) :
    (∑ y ∈ range roof, t.flow θ x y) + (∑ y ∈ population, t.high θ x y) =
    ∑ y ∈ (range roof).filter (eligible θ x), t.sent (date θ x) x (left θ x) y := by
  have hh : (∑ y ∈ population, t.high θ x y) = ∑ y ∈ range roof, t.high θ x y :=
    sum_subset (filter_subset _ _) (fun _ _ hn => by
      by_contra! he; exact hn (t.high_support hθ he))
  rw [hh,← sum_add_distrib,sum_filter]
  exact sum_congr rfl fun y _ => t.outgoing θ x y

theorem chosen (hd : 0 < date θ x) :
    (range roof).filter (eligible θ x) = (t.policy (date θ x)).children (index (date θ x)) x := by
  ext y
  rw [mem_filter,Kernel.mem,t.active_edge]
  constructor
  · exact fun h => ⟨h.2.2.2,h.2.2.1⟩
  · intro h
    have he : eligible θ x y := ⟨hd,h.2,h.1⟩
    exact ⟨mem_range.mpr (eligible_parent he).2,he⟩

def dispatch (hθ : 1 ≤ θ ∧ θ ≤ 3) (x : ℕ) :
    Dispatch (t.due θ x)
      ((∑ y ∈ range roof, t.flow θ x y) + ∑ y ∈ population, t.high θ x y) := by
  rw [t.transfer hθ]
  simp only [due]
  by_cases hd : 0 < date θ x
  · have hl := (live_date hd).spec
    rw [ite_eq_left hd,t.chosen hd]
    exact (t.policy _).dispatch (e_pos _).le hl.2.2.1 hl.2.2.2.1 _ _ le_rfl
  · rw [ite_eq_right hd]
    apply inactive
    exact sum_nonneg fun _ hy => (hd (mem_filter.mp hy).2.1).elim

theorem discharge_at (θ : ℝ) (hy : y ∈ population) :
    Discharge y (PhysicalProof.env U y) (t.high θ (collatzAccel y) y) := by
  have hz := zero_discharge (v:=PhysicalProof.env U y) hy
    (le_trans (by norm_num : (0:ℝ) ≤ 1/64) (le_max_right _ _))
  simp only [high,received]
  split
  · rename_i hb
    split
    · rename_i he
      exact t.discharge he.1 hy hb.2.2 _
    · exact hz
  · exact hz

/-- A concrete finite network constructed solely from the profiles and
the threshold. Every transferred amount is indexed by the actual site.
The high owner map is exactly the accelerated forward Collatz step. -/
def network (θ : ℝ) (hθ : 1 ≤ θ ∧ θ ≤ 3) :
    LocalFlow population (PhysicalProof.env U) where
  sites := range roof
  due := t.due θ
  signed := Contact.signed U θ
  loss := t.loss θ
  flow := t.flow θ
  high := t.high θ
  owner := collatzAccel
  budget := fun x _ => t.budget θ x
  move := fun x _ => t.dispatch hθ x
  unique := by
    intro y hy
    refine ⟨payer_site hy,?_⟩
    intro x _ hx
    exact ite_eq_right (fun he => hx he.1.symm)
  crossing := fun _ hy => t.discharge_at θ hy

def funded (θ : ℝ) (hθ : 1 ≤ θ ∧ θ ≤ 3) :
    PhysicalProof.Funding U θ (t.network θ hθ) where
  owner := id
  active := (range (2^144)).filter
    (fun y => Ray.primaryValue U (y%3^21)*Ray.signedAt 21 y θ ≠ 0)
  range_eq := rfl
  member := by
    intro y hy
    exact mem_range.mpr ((mem_range.mp (mem_filter.mp hy).1).trans_le
      (Nat.pow_le_pow_right (by decide) (by decide : 144 ≤ 14274)))
  one := Set.injOn_id _
  honors := by
    intro y hy
    change _ ≤ signed U θ y
    rw [signed,ite_eq_left (mem_range.mp (mem_filter.mp hy).1)]
  rest := by
    intro i _ hn
    change 0 ≤ signed U θ i
    by_cases hi : i < 2^144
    · have h₁ : Ray.primaryValue U (i%3^21)*Ray.signedAt 21 i θ = 0 := by
        by_contra! h'
        exact hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h'⟩,rfl⟩)
      rw [signed,ite_eq_left hi,h₁]
    · rw [signed,ite_eq_right hi]

theorem boundary_balance (θ : ℝ) (hθ : 1 ≤ θ ∧ θ ≤ 3) :
    Ray.lowSigned (2^144) (Ray.primaryValue U) θ ≤
      (∑ x ∈ range roof, t.loss θ x) + ∑ y ∈ population, PhysicalProof.payout U y :=
  (t.funded θ hθ).sum.trans ((t.network θ hθ).done.bound
    (fun _ _ => le_max_right _ _))

end Tables

#print axioms Tables.incoming
#print axioms Tables.transfer
#print axioms Tables.network
#print axioms Tables.funded
#print axioms Tables.boundary_balance

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
