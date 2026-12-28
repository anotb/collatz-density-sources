module
public import D37SourceTrace
public import D37SourceDuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! One local sufficient condition combining the finite projection, age,
pressure and conditional path estimates. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Trace

variable {s μ : ℝ} (t : Trace s μ)

/-- The upper bound on the unweighted comparison, needed at a stage
change. The same estimate is used for every trit prefix length. -/
theorem energy (j : ℕ) (hj : j ≤ 8980) :
    (∑ x ∈ t.nodes j, t.prob j x * t.Z j x) ≤ μ := by
  induction j with
  | zero => simpa only [Z,mul_one] using t.initial
  | succ j ih =>
    let f := fun i d => t.Z j i * t.price j i d^16
    refine le_trans (le_of_eq (t.transition (j:=j) (by omega) f)) ?_
    refine le_trans ?_ (ih (by omega))
    refine sum_le_sum ?_
    intro x hx
    unfold f
    rw [← mul_sum,div_le_iff₀ (by norm_num : (0:ℝ)<3),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (t.checked j (by omega) x hx)
        (t.Z_pos j (by omega) hx).le) (t.nonneg j (by omega) _ hx)

def K (b j : ℕ) (site : ℕ → ℕ) (x : ℕ) : ℝ :=
  (3:ℝ)^b * ∑ y ∈ t.nodes j with site y%3^b=x, t.prob j y*t.Z j y

theorem K_nonneg (b j : ℕ) (hj : j ≤ 8980) (site : ℕ → ℕ) (x : ℕ) :
    0 ≤ t.K b j site x := by
  refine mul_nonneg (by positivity) (sum_nonneg ?_)
  intro y hy
  exact mul_nonneg (t.nonneg _ hj _ (mem_filter.mp hy).1)
    (t.Z_pos _ hj (mem_filter.mp hy).1).le

theorem K_sum (b j : ℕ) (hj : j ≤ 8980) (site : ℕ → ℕ) :
    ∑ x ∈ range (3^b), t.K b j site x ≤ (3:ℝ)^b*μ := by
  unfold K
  rw [← mul_sum,sum_fiberwise_of_maps_to
    (g:=fun y => site y%3^b) (s:=t.nodes j)
    (fun y _ => mem_range.mpr (Nat.mod_lt _ (by positivity)))]
  exact mul_le_mul_of_nonneg_left (t.energy j hj) (by positivity)

def switchGrid (v : Trace s 1) (j : ℕ) (site : ℕ → ℕ) (X : Finset ℕ)
    (hX : ∀ x ∈ X, x ≤ 2^14233 ∧ Odd x) : SwitchGrid where
  Q := 3^(21+(min (j+1) 8980))
  odd := Odd.pow (by decide : Odd (3:ℕ))
  sites := X.filter (fun x => 3^(21+(min (j+1) 8980)) ≤ x)
  K := v.K (21+(min (j+1) 8980)) (min (j+1) 8980) site
  positive := v.K_nonneg _ _ (min_le_right _ _) _
  mean := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    simpa only [mul_one] using v.K_sum (21+(min (j+1) 8980)) _ (min_le_right (j+1) 8980) site
  window := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact ⟨hb,hX x ha⟩

#print axioms energy
#print axioms switchGrid

end Trace

namespace PhysicalProof
abbrev Grid := Ray.Grid (Ray.catalog 9002 14234)
def depth (j : ℕ) := 21+(j+1)

theorem depth_lt {j : ℕ} (hj : j < 8980) : depth j < 9002 := by unfold depth;omega

theorem strip_scale {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    ((3:ℝ)^c)^(depth j) ≤ ((3:ℝ)^c)^21 * e (1.585*c*(j+1:ℕ)) := by
  have h₃ : (3:ℝ) ≤ e 1.585 := by
    unfold e
    apply power_bottom 317 200 <;> norm_num
  have h₁ : (3:ℝ)^c ≤ e (1.585*c) := by
    refine (Real.rpow_le_rpow (by norm_num) h₃ hc).trans_eq ?_
    exact (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
  rw [depth,pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) h₁ (j+1)).trans_eq ?_
  unfold e
  rw [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- The actual finite sets of trit losses, with no hypothesis on their
distribution on the grid. -/
structure Slices (g : Grid) where
  sites : ℕ → ℕ → Finset ℕ
  address : ℕ → ℕ → ℕ
  physical : ∀ j < 8980, ∀ i ∈ g.law.events, ∀ y ∈ sites j i,
    y < 2^14233 ∧ Ray.Incident (depth j) y (g.cut i)

variable {g : Grid} {s μ : ℝ}

def Slices.V (q : Slices g) (t : Trace s μ) (j : ℕ) : ℕ → ℝ :=
  t.physical (depth j) j (fun x => q.address j x%3^(depth j))

theorem Slices.mean (q : Slices g) (t : Trace s μ) {j : ℕ} (hj : j < 8980) :
    Ray.normalizedMean (depth j) (q.V t j) = t.records.delta j :=
  t.physical_mean hj _ (fun _ _ => Nat.mod_lt _ (by positivity))

def Slices.cost (q : Slices g) (t : Trace s μ) (j : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  ∑ y ∈ q.sites j i, q.V t j (y%3^(depth j)) * (y:ℝ)^(c-1)

theorem Slices.compare (q : Slices g) (t : Trace s μ) {j : ℕ} (hj : j < 8980) (c : ℝ) :
    g.law.avg (q.cost t j c) ≤ g.law.avg (fun i =>
      ∑ y ∈ range (2^14233), q.V t j (y%3^(depth j)) *
          Ray.stripAt (depth j) 14233 y c (g.cut i)) :=
  g.law.mono fun i hi =>
    Ray.capture (t.physical_nn hj _ _) c (g.support i hi).1 _ (q.physical j hj i hi)

theorem Slices.prime (q : Slices g) (t : Trace lateSlope μ) {j : ℕ} (hj : j < 8980) :
    g.law.avg (q.cost t j c₀) ≤
      e (1.585*c₀*(j+1:ℕ)) * rawStrip g.law t.records j := by
  have hc : 0 < c₀ := by norm_num [c₀]
  have hp : ∀ x, 0 ≤ q.V t j x := t.physical_nn hj _ _
  have h := (q.compare t hj c₀).trans
    (Ray.physical_primary g (depth_lt hj) (by decide) (by decide : 14233 ≤ 14234)
      hp (2^14233))
  rw [q.mean t hj] at h
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have hm : 0 ≤ Ray.G 1 := by linarith only [Ray.G_bounds.1]
  refine h.trans ((mul_le_mul_of_nonneg_right (strip_scale hc.le j)
    (mul_nonneg (t.records.nonnegative _ hj) (mul_nonneg hm hd))).trans_eq ?_)
  rw [rawStrip,g.marker]
  unfold c₀
  ring

theorem Slices.turn (q : Slices g) {u : Row} (hu : Admissible u)
    (t : Trace u.slope 1) {j : ℕ} (hj : j < 8980) :
    g.law.avg (fun i => e (-u.B)*q.cost t j u.c i) ≤
      9*(e (1.585*u.c*(j+1:ℕ)-u.B)*t.records.delta j)*
        (3:ℝ)^(22*u.c)*(d u.c-1)/(2*u.c) := by
  have hc : c₀ ≤ u.c := by unfold c₀;linarith only [hu.low,hu.monotone]
  have hc' : 0 < u.c := lt_of_lt_of_le (by norm_num [c₀]) hc
  have hhi : u.c ≤ 0.072 := by linarith only [hu.high]
  have hp : ∀ x, 0 ≤ q.V t j x := t.physical_nn hj _ _
  have h := (q.compare t hj u.c).trans
    (Ray.physical_later g (depth_lt hj) (by decide) (by decide : 14233 ≤ 14234)
      hp (2^14233) hc hhi)
  rw [q.mean t hj] at h
  have hd := sub_nonneg.mpr (d_bound hc'.le (by linarith only [hu.high])).1
  have h₀ : ((3:ℝ)^u.c)^21 ≤ (3:ℝ)^(22*u.c) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith only [hc'])
  have h₁ := (strip_scale hc'.le j).trans
    (mul_le_mul_of_nonneg_right h₀ (e_pos _).le)
  rw [Ray.avg_mul]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right h₁ (mul_nonneg
      (t.records.nonnegative _ hj) (by positivity)))) (e_pos _).le).trans_eq ?_
  rw [sub_eq_add_neg (1.585*u.c*(j+1:ℕ)),e_add]
  ring

#print axioms Slices.prime
#print axioms Slices.turn

end PhysicalProof

namespace PhysicalProof

variable {g : Grid} {μ : ℝ}

structure FirstLoss (g : Grid) where
  set : Slices g
  age : ℕ → ℕ → ℕ → ℝ
  late : ∀ j < 8980, ∀ i ∈ g.law.events, ∀ y ∈ set.sites j i,
    1.5*(j+1:ℕ)-200 ≤ age j i y

def FirstLoss.site (b : FirstLoss g) (t : Trace lateSlope μ) (j i : ℕ) : ℝ :=
  ∑ y ∈ b.set.sites j i,
    e (-κ₀*(b.age j i y-1))*(b.set.V t j (y%3^(depth j))*(y:ℝ)^(c₀-1))

def FirstLoss.bill (b : FirstLoss g) (t : Trace lateSlope μ) (i : ℕ) : ℝ :=
  ∑ j ∈ range 8980, b.site t j i

theorem FirstLoss.bound (b : FirstLoss g) (t : Trace lateSlope μ) :
    g.law.avg (b.bill t) ≤ initialCharge g.law.moment t.records := by
  let z := fun j : ℕ => 1.585*c₀*(j+1:ℕ)
  have h (j : ℕ) (hj : j < 8980) :
      g.law.avg (b.site t j) ≤ e (activeLoss (j+1:ℕ))*rawStrip g.law t.records j := by
    have k := e_pos (z j)
    have hz := div_nonneg (e_pos (activeLoss (j+1:ℕ))).le k.le
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (b.set.prime t hj) hz).trans_eq ?_)
    · rw [← Ray.avg_mul]
      apply g.law.mono
      intro i hi
      rw [Slices.cost,mul_sum]
      apply sum_le_sum
      intro y hy
      have h₁ : e (-κ₀*(b.age j i y-1)) ≤ e (activeLoss (j+1:ℕ))/e (z j) :=
        (le_div_iff₀ k).mpr (late_event _ _ (b.late j hj i hi y hy))
      have hn : 0 ≤ b.set.V t j (y%3^(depth j)) := t.physical_nn hj _ _ _
      exact mul_le_mul_of_nonneg_right h₁ (mul_nonneg hn (by positivity))
    · change _ / e (z j) * (e (z j) * _) = _
      rw [← mul_assoc,div_mul_cancel₀ _ k.ne']
  unfold bill
  rw [Ray.avg_sum]
  refine (sum_le_sum (fun j hj => h j (mem_range.mp hj))).trans_eq ?_
  rw [initialCharge,mul_sum]
  exact sum_congr rfl fun j _ => by unfold rawStrip;ring

/-- Each short payment is bounded by one set of physically observed
terminals at its date. -/
structure EarlyTurn (u : Row) (cost : ℝ) where
  dates : Finset ℕ
  sites : ℕ → Finset ℕ
  cap : ∀ n ∈ dates, (n:ℝ) < u.q*14233/u.κ
  history : ∀ n ∈ dates,
    Duration.History 14233 ((u.q*14233-u.κ*n)/u.r) n (sites n)
  debit : cost ≤ ∑ n ∈ dates, e (-u.B-u.κ*n) *
    (∑ y ∈ sites n, (y:ℝ)^(-(1-u.c))*(collatzAccel^[n] y:ℝ)^(-u.r))

def EarlyTurn.done (w : Duration.Profile) {u : Row} {cost : ℝ} (b : EarlyTurn u cost)
    (hu : Admissible u) : Short u cost :=
  ⟨b.dates,fun n => e (-u.B-u.κ*n) *
    (∑ y ∈ b.sites n, (y:ℝ)^(-(1-u.c))*(collatzAccel^[n] y:ℝ)^(-u.r)),
    b.cap,fun n hn => w.later hu (b.cap n hn) (b.history n hn),b.debit⟩

/-- A switch is charged on a set of physical roots via the conditional
energy determined by the comparison trace. -/
structure Reset (u : Row) (cost : ℝ) where
  trace : Trace u.slope 1
  roots : Finset ℕ
  address : ℕ → ℕ → ℕ
  size : ∀ x ∈ roots, x ≤ 2^14233 ∧ Odd x
  debit : cost ≤ ∑ j ∈ range 8980,
    (trace.switchGrid j (address j) roots size).weight *
      e u.shiftExp/44/e u.slope^(j+1)

def Reset.done {u : Row} {cost : ℝ} (q : Reset u cost) : Switch u cost :=
  ⟨fun j => q.trace.switchGrid j (q.address j) q.roots q.size,q.debit⟩

structure Turn (g : Grid) (u : Row) (a : Later) where
  trace : Trace u.slope 1
  drops : ∀ i ∈ g.law.events, Sheet u.prev u.b (e u.t) (a.small i)
  exits : ∀ i ∈ g.law.events, Sheet u.c u.B (3^23) (a.low i)
  active : ∀ i ∈ g.law.events, Reset u (a.replacement i)
  short : ∀ i ∈ g.law.events, EarlyTurn u (a.short i)
  sets : Slices g
  debit : ∀ i ∈ g.law.events,
    a.trit i ≤ ∑ j ∈ range 8980, e (-u.B)*sets.cost trace j u.c i

def Turn.done (w : Duration.Profile) {u : Row} {a : Later} (b : Turn g u a)
    (hu : Admissible u) : LaterBounds g.law u a :=
  LocalTurn.done
    ⟨b.trace.records,b.drops,b.exits,fun i hi => (b.active i hi).done,
      fun i hi => (b.short i hi).done w hu,fun j i => e (-u.B)*b.sets.cost b.trace j u.c i,
      b.debit,fun _ hj => b.sets.turn hu b.trace hj⟩ hu

#print axioms FirstLoss.bound
#print axioms EarlyTurn.done
#print axioms Turn.done

end PhysicalProof

namespace PhysicalProof

def env (U : ℕ → ℕ) (x : ℕ) := max (Ray.primaryValue U x) (1/64)
def payout (U : ℕ → ℕ) (x : ℕ) := cap x (env U x)

variable {U W : ℕ → ℕ} {S : Finset ℕ} {M : ℕ} {g : Grid}

/-- All entries of the signed low sum must be funded in the local
network, with no assumption on their total value. -/
structure Funding (U : ℕ → ℕ) (cut : ℝ) (f : LocalFlow S (env U)) where
  owner : ℕ → ℕ
  active : Finset ℕ
  range_eq : active = (range (2^144)).filter
    (fun y => Ray.primaryValue U (y%3^21)*Ray.signedAt 21 y cut ≠ 0)
  member : ∀ y ∈ active, owner y ∈ f.sites
  one : Set.InjOn owner active
  honors : ∀ y ∈ active,
    Ray.primaryValue U (y%3^21)*Ray.signedAt 21 y cut ≤ f.signed (owner y)
  rest : ∀ i ∈ f.sites, i ∉ active.image owner → 0 ≤ f.signed i

theorem Funding.sum {cut : ℝ} {f : LocalFlow S (env U)} (h : Funding U cut f) :
    Ray.lowSigned (2^144) (Ray.primaryValue U) cut ≤ ∑ i ∈ f.sites, f.signed i := by
  have hs : h.active.image h.owner ⊆ f.sites := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact h.member x hx
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs h.rest)
  rw [sum_image h.one]
  refine le_trans (le_of_eq ?_) (sum_le_sum h.honors)
  rw [h.range_eq]
  unfold Ray.lowSigned
  symm
  exact sum_subset (filter_subset _ _) (by
    intro x hx hn
    by_contra! h'
    exact hn (mem_filter.mpr ⟨hx,h'⟩))

def earlyBill (f : ℕ → ℕ → ℝ) (i : ℕ) := ∑ j ∈ range 8980, f i j

/-- Primitive finite witnesses for the physical part of the route.
All proofs involving a price or the expectation of a collection of sites
are constructed separately, before the source is assembled. -/
structure Data (U : ℕ → ℕ) (S : Finset ℕ) (g : Grid) where
  origins : ∀ x ∈ S, Origin x
  steps : ℕ → LocalFlow S (env U)
  funding : ∀ i ∈ g.law.events, Funding U (g.cut i) (steps i)
  μ : ℝ
  mean : μ = Ray.normalizedMean 21 (Ray.primaryValue U)
  trace : Trace lateSlope μ
  paid : FirstLoss g
  early : ℕ → ℕ → ℝ
  short0 : ∀ i ∈ g.law.events, ∀ j < 8980,
    Duration.ByAge (1.58496*(21+(j+1:ℕ))) (1.5*(j+1:ℕ)-200) (early i j)
  quick : ℕ → ℝ
  fast0 : ∀ i ∈ g.law.events, Duration.ByAge 14233 (0.9473*14233-200) (quick i)
  t₁ : Later
  t₂ : Later
  t₃ : Later
  turn1 : Turn g first t₁
  turn2 : Turn g second t₂
  turn3 : Turn g third t₃
  debit : ∀ i ∈ g.law.events, (∑ x ∈ (steps i).sites, (steps i).loss x) ≤
    paid.bill trace i + earlyBill early i + quick i +
      t₁.total i + t₂.total i + t₃.total i

theorem Data.valid (a : Data U S g) (hl : Low)
    (h : Profile.Checked Profile.primary U) (ht : Profile.HasTotal Profile.primary U)
    (hd : Duration.IntegerRows W M) : Construction S (payout U) (env U) := by
  let w := hd.profile
  refine ⟨⟨hl,a.origins,fun _ _ => le_max_right _ _,fun _ _ => rfl,g.law,
    fun i => (a.steps i).done,a.μ,?_,a.trace.records,a.paid.bill a.trace,
    fun i => ∑ j ∈ range 8980, a.early i j,a.quick,a.t₁,a.t₂,a.t₃,
    ?_,a.debit,a.paid.bound a.trace,?_,?_,a.turn1.done w first_ok,
    a.turn2.done w second_ok,a.turn3.done w third_ok⟩⟩
  · rw [a.mean]
    exact Ray.primary_raw h ht
  · rw [a.mean]
    refine (Ray.actual_opening g (by decide) (by decide) (Profile.gate h).nonneg
      (Profile.gate h).upper).trans ?_
    exact g.law.mono (fun i hi => (a.funding i hi).sum)
  · apply g.law.uniform
    intro i hi
    apply sum_le_sum
    intro j hj
    exact ((a.short0 _ hi _ (mem_range.mp hj)).done w (by positivity)).bound
  · exact g.law.uniform _ _ (fun i hi => ((a.fast0 _ hi).done w (by norm_num)).bound)

theorem Data.crossings (a : Data U S g) (hl : Low)
    (h : Profile.Checked Profile.primary U) (ht : Profile.HasTotal Profile.primary U)
    (hd : Duration.IntegerRows W M) :
    Crossings S (payout U) (env U) ∧ Prune.Envelope S (env U) :=
  ⟨Source.crossings (a.valid hl h ht hd),
    ⟨Ray.primaryValue U,Profile.gate h,fun _ _ => le_rfl⟩⟩

#print axioms Funding.sum
#print axioms Data.valid
#print axioms Data.crossings

end PhysicalProof

end
end CollatzLocal.Narrow.DensityRoute.Port.Source
end
