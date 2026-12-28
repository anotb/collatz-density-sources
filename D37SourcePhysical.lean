module
public import D37Source
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


/-- The primitive comparison underlying the low threshold sums. -/
theorem shell_step {x c : ℝ} (hx : 1 ≤ x) (hc : 0 < c) (hu : c ≤ 1) :
    x^c / x + (x-1)^c/c ≤ x^c/c := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx1 : 0 ≤ x-1 := sub_nonneg.mpr hx
  have ht : 0 ≤ (x-1)/x := by positivity
  have h := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ (x-1)/x-1 by linarith only [ht]) hc.le hu
  rw [show 1+((x-1)/x-1) = (x-1)/x by ring,
      Real.div_rpow hx1 hx0.le, div_le_iff₀ (by positivity)] at h
  have he : (1+c*((x-1)/x-1))*x^c = x^c - x^c/x*c := by
    field_simp; ring
  rw [he] at h
  rw [le_div_iff₀ hc,add_mul,div_mul_cancel₀ _ hc.ne']
  linarith only [h]

theorem shell_sum {s : Finset ℕ} {c L : ℝ} (hc : 0 < c) (hu : c ≤ 1)
    (hL : 0 ≤ L) (hs : ∀ x ∈ s, 0 < x ∧ (x:ℝ) ≤ L) :
    (∑ x ∈ s, (x:ℝ)^c/x) ≤ L^c/c := by
  induction s using Finset.induction_on_max generalizing L with
  | empty => rw [sum_empty];positivity
  | insert x s ht ih =>
    obtain ⟨hp,hx⟩ := hs x (mem_insert_self _ _)
    have hp' : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x from hp)
    have hi := ih (L:=(x:ℝ)-1) (sub_nonneg.mpr hp') (by
      intro y hy
      have hy' : (y:ℝ)+1 ≤ x := by exact_mod_cast (show y+1 ≤ x from ht y hy)
      exact ⟨(hs y (mem_insert_of_mem hy)).1, by linarith only [hy']⟩)
    rw [sum_insert (show x ∉ s from fun h => (lt_irrefl _ (ht x h)))]
    exact (add_le_add le_rfl hi).trans ((shell_step hp' hc hu).trans
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (zero_le_one.trans hp') hx hc.le) hc.le))

/-- A sheet is indexed by the physical sites charged, with no repetition. -/
structure Sheet (c b L cost : ℝ) where
  site : Finset ℕ
  pay : ℕ → ℝ
  size : ∀ x ∈ site, 0 < x ∧ (x:ℝ) ≤ L
  amount : ∀ x ∈ site, pay x ≤ e (-b)*((x:ℝ)^c/x)
  sum : cost ≤ ∑ x ∈ site, pay x

theorem Sheet.bound {c b L cost : ℝ} (s : Sheet c b L cost) (hc : 0 < c)
    (hu : c ≤ 1) (hL : 0 ≤ L) : cost ≤ e (-b)*(1+L^c/c) := by
  refine s.sum.trans ((sum_le_sum s.amount).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((shell_sum hc hu hL s.size).trans
    (le_add_of_nonneg_left zero_le_one)) (e_pos _).le

theorem Row.small_sheet (w : Row) (hw : Admissible w) {cost : ℝ}
    (s : Sheet w.prev w.b (e w.t) cost) : cost ≤ w.drop := by
  have hc : 0 < w.prev := by linarith only [hw.low]
  have hu : w.prev ≤ 1 := by linarith only [hw.monotone,hw.high]
  refine (s.bound hc hu (e_pos _).le).trans_eq ?_
  have he : (e w.t)^w.prev = e (w.prev*w.t) := by
    rw [mul_comm]
    exact (Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2) _ _).symm
  rw [he,Row.drop,show w.prev*w.t-w.b = -w.b+w.prev*w.t by ring,e_add]
  ring

theorem Row.low_sheet (w : Row) (hw : Admissible w) {cost : ℝ}
    (s : Sheet w.c w.B (3^23) cost) : cost ≤ w.lowExit := by
  have hc : 0 < w.c := by linarith only [hw.low,hw.monotone]
  have hu : w.c ≤ 1 := by linarith only [hw.high]
  refine (s.bound hc hu (by norm_num)).trans_eq ?_
  have h : ((3:ℝ)^23)^w.c = (3:ℝ)^(23*w.c) := by
    rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [h,Row.lowExit]

/-- The uniform trit-grid comparison in the switch debit. -/
structure SwitchGrid where
  Q : ℕ
  odd : Odd Q
  sites : Finset ℕ
  K : ℕ → ℝ
  positive : ∀ r, 0 ≤ K r
  mean : (∑ r ∈ range Q, K r) ≤ (Q:ℝ)
  window : ∀ x ∈ sites, Q ≤ x ∧ x ≤ 2^14233 ∧ Odd x

def SwitchGrid.weight (g : SwitchGrid) : ℝ :=
  ∑ x ∈ g.sites, g.K (x%g.Q)/x

theorem SwitchGrid.row (g : SwitchGrid) (r : ℕ) :
    (g.Q:ℝ) * (∑ x ∈ g.sites with x%g.Q = r, (1:ℝ)/x) ≤ 14234 := by
  by_cases h : g.Q ≤ 2^14233
  · have hh := spaced (L:=g.Q) (U:=2^14233) (r:=r)
        (S:=g.sites.filter (fun x => x%g.Q = r)) g.odd le_rfl h (by
          intro x hx
          obtain ⟨ha,hb⟩ := mem_filter.mp hx
          exact ⟨(g.window x ha).1,(g.window x ha).2.1,(g.window x ha).2.2,hb⟩)
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
    have hq : 1 ≤ (g.Q:ℝ) := by exact_mod_cast (show 1 ≤ g.Q from g.odd.pos)
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,Real.log_nonneg hq,Real.log_two_lt_d9]
  · have hs : g.sites = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h ((g.window x hx).1.trans (g.window x hx).2.1)
    simp [hs]

theorem SwitchGrid.bound (g : SwitchGrid) : g.weight ≤ 14234 := by
  have hq : (0:ℝ) < g.Q := by exact_mod_cast g.odd.pos
  apply le_of_mul_le_mul_left _ hq
  unfold weight
  rw [← sum_fiberwise_of_maps_to (t:=range g.Q) (g:=fun x => x%g.Q)
      (fun x _ => mem_range.mpr (Nat.mod_lt x g.odd.pos)),mul_sum]
  calc
    _ ≤ ∑ r ∈ range g.Q, g.K r * 14234 := by
      apply sum_le_sum
      intro r _
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (g.row r) (g.positive r))
      rw [mul_sum,mul_sum,mul_sum]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
      ring
    _ ≤ _ := by rw [← sum_mul];exact mul_le_mul_of_nonneg_right g.mean (by norm_num)

theorem discounted_subtotal {r p : ℝ} (hr : 1 < r) (hp : 0 ≤ p) (n : ℕ) :
    (∑ j ∈ range n, p / r^(j+1)) ≤ p/(r-1) := by
  have hp' : 0 < r := lt_trans zero_lt_one hr
  have key : (∑ j ∈ range n, p / r^(j+1))*(r-1)+p/r^n = p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,add_assoc]
      have h : p/r^(n+1)*(r-1)+p/r^(n+1)=p/r^n := by
        rw [pow_succ];field_simp;ring
      rw [h,ih]
  rw [le_div_iff₀ (sub_pos.mpr hr)]
  exact le_trans (le_add_of_nonneg_right (by positivity)) key.le

structure Switch (w : Row) (cost : ℝ) where
  grid : ℕ → SwitchGrid
  sum : cost ≤ ∑ j ∈ range 8980,
    (grid j).weight * e w.shiftExp / 44 / e w.slope^(j+1)

theorem Switch.bound {w : Row} {cost : ℝ} (s : Switch w cost) (hw : Admissible w) :
    cost ≤ w.change := by
  have hp : 1 < e w.slope := by
    have h : 1.05 ≤ e w.slope := by
      unfold e
      apply power_bottom 2 25 <;> norm_num
      linarith only [hw.growth]
    linarith only [h]
  have he := e_pos w.shiftExp
  refine s.sum.trans ?_
  calc
    _ ≤ ∑ j ∈ range 8980, (14234*e w.shiftExp/44)/e w.slope^(j+1) := by
      apply sum_le_sum
      intro j _
      have hq := e_pos w.slope
      gcongr
      exact (s.grid j).bound
    _ ≤ _ := (discounted_subtotal hp (by positivity : 0 ≤ 14234*e w.shiftExp/44)
      8980).trans_eq (by rw [Row.change,div_div])

theorem tight_affine (w : Row) (hw : Admissible w) {j : ℝ}
    (hj : 0 ≤ j) (hj' : w.κ*j ≤ w.q*14233) :
    -w.B+(0.53534-(1-w.c))*14233+(0.437705-w.κ)*j+
      (0.465-w.r)*(w.q*14233-w.κ*j)/w.r ≤ w.fastExp := by
  let f := fun (x : ℝ) => -w.B+(0.53534-(1-w.c))*14233+
      (0.437705-w.κ)*x+(0.465-w.r)*(w.q*14233-w.κ*x)/w.r
  let p := w.q*14233/w.κ
  have h0 : f 0 ≤ w.fastExp := by
    have h := le_max_left ((0.465-w.r)*w.q/w.r) ((0.437705-w.κ)*w.q/w.κ)
    calc
      f 0 = 14233*(0.53534-(1-w.c)+(0.465-w.r)*w.q/w.r)-w.B := by unfold f; ring
      _ ≤ _ := by unfold Row.fastExp; linarith only [h]
  have hk := hw.kpos
  have hp : f p ≤ w.fastExp := by
    have h := le_max_right ((0.465-w.r)*w.q/w.r) ((0.437705-w.κ)*w.q/w.κ)
    calc
      f p = 14233*(0.53534-(1-w.c)+(0.437705-w.κ)*w.q/w.κ)-w.B := by
        unfold f p
        rw [mul_div_cancel₀ _ hk.ne', sub_self, mul_zero, zero_div]
        ring
      _ ≤ _ := by unfold Row.fastExp; linarith only [h]
  have hle : j ≤ p := (le_div_iff₀ hk).mpr (by rw [mul_comm]; exact hj')
  have ha : f j = f 0 + (0.437705-w.κ-(0.465-w.r)*w.κ/w.r)*j := by
    unfold f;ring
  have hb : f p = f 0 + (0.437705-w.κ-(0.465-w.r)*w.κ/w.r)*p := by
    unfold f;ring
  change f j ≤ w.fastExp
  rcases le_total (0.437705-w.κ-(0.465-w.r)*w.κ/w.r) 0 with h|h
  · exact (show f j ≤ f 0 by
      rw [ha];exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h hj)).trans
        h0
  · exact (show f j ≤ f p by
      rw [ha,hb];exact add_le_add_right (mul_le_mul_of_nonneg_left hle h) _).trans
        hp

structure Short (w : Row) (cost : ℝ) where
  dates : Finset ℕ
  amount : ℕ → ℝ
  cap : ∀ j ∈ dates, (j:ℝ) < w.q*14233/w.κ
  perDate : ∀ j ∈ dates, amount j ≤ 88 * e (-w.B+
    (0.53534-(1-w.c))*14233+(0.437705-w.κ)*j+
    (0.465-w.r)*(w.q*14233-w.κ*j)/w.r)
  sum : cost ≤ ∑ j ∈ dates, amount j

theorem Short.bound {w : Row} {cost : ℝ} (s : Short w cost) (hw : Admissible w) :
    cost ≤ w.fast := by
  have hc : s.dates ⊆ range 15000 := by
    intro j hj
    exact mem_range.mpr (by exact_mod_cast (s.cap j hj).trans_le hw.time)
  have hd : (s.dates.card:ℝ) ≤ 15000 := by
    have h := card_le_card hc
    rw [card_range] at h
    exact_mod_cast h
  refine s.sum.trans ?_
  have ht : 0 < e w.fastExp := e_pos _
  calc
    _ ≤ ∑ _j ∈ s.dates, 88*e w.fastExp := by
      apply sum_le_sum
      intro j hj
      have h1 := ((lt_div_iff₀ hw.kpos).mp (s.cap j hj)).le
      have h2 := tight_affine w hw (j:=j) (by positivity) (by rw [mul_comm];exact h1)
      exact (s.perDate j hj).trans (mul_le_mul_of_nonneg_left (e_mono h2) (by norm_num))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Row.fast]
      exact (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 88*e w.fastExp)).trans_eq (by ring)

#print axioms Row.small_sheet
#print axioms Switch.bound
#print axioms Short.bound

/-- Convert an ordinary pointwise estimate at each cutoff into an
estimate with the weights for the physical threshold. -/
theorem Law.uniform (l : Law) (f : ℕ → ℝ) (b : ℝ) (h : ∀ i ∈ l.events, f i ≤ b) :
    l.avg f ≤ b :=
  (l.mono (g:=fun _ => b) h).trans_eq (l.const b)

theorem Law.sum_over (l : Law) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    l.avg (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, l.avg (f j) := by
  unfold Law.avg
  simp only [mul_sum]
  rw [sum_comm]

structure LocalTurn (l : Law) (w : Row) (t : Later) where
  records : Records w.slope 1
  drops : ∀ i ∈ l.events, Sheet w.prev w.b (e w.t) (t.small i)
  exits : ∀ i ∈ l.events, Sheet w.c w.B (3^23) (t.low i)
  active : ∀ i ∈ l.events, Switch w (t.replacement i)
  short : ∀ i ∈ l.events, Short w (t.short i)
  charge : ℕ → ℕ → ℝ
  cover : ∀ i ∈ l.events, t.trit i ≤ ∑ j ∈ range 8980, charge j i
  strip : ∀ j < 8980, l.avg (charge j) ≤
    9 * (e (1.585*w.c*(j+1:ℕ)-w.B) * records.delta j) *
      (3:ℝ)^(22*w.c) * (d w.c-1)/(2*w.c)

def LocalTurn.done {l : Law} {w : Row} {t : Later} (b : LocalTurn l w t)
    (hw : Admissible w) : LaterBounds l w t := by
  refine ⟨b.records,l.uniform _ _ (fun i hi => w.small_sheet hw (b.drops i hi)),
    l.uniform _ _ (fun i hi => (b.active i hi).bound hw),?_,
    l.uniform _ _ (fun i hi => w.low_sheet hw (b.exits i hi)),
    l.uniform _ _ (fun i hi => (b.short i hi).bound hw)⟩
  refine (l.mono b.cover).trans ?_
  rw [l.sum_over]
  refine (sum_le_sum (fun j hj => b.strip j (mem_range.mp hj))).trans_eq ?_
  rw [Row.trit,Records.cost,mul_sum,sum_mul,sum_mul,sum_div]

/-- At step j, the age test is applied to each individual site before
discarding its location in the trit grid. -/
structure LateSlice (l : Law) (j : ℕ) (C : ℝ) where
  sites : ℕ → Finset ℕ
  amount : ℕ → ℕ → ℝ
  age : ℕ → ℕ → ℝ
  nonneg : ∀ i ∈ l.events, ∀ x ∈ sites i, 0 ≤ amount i x
  late : ∀ i ∈ l.events, ∀ x ∈ sites i, 1.5*(j+1:ℕ)-200 ≤ age i x
  projected : l.avg (fun i => ∑ x ∈ sites i, amount i x) ≤ C

def LateSlice.value {l : Law} {j : ℕ} {C : ℝ} (s : LateSlice l j C) (i : ℕ) : ℝ :=
  ∑ x ∈ s.sites i, (e (-κ₀*(s.age i x-1))*e (1.585*c₀*(j+1:ℕ))) * s.amount i x

theorem LateSlice.bound {l : Law} {j : ℕ} {C : ℝ} (s : LateSlice l j C) :
    l.avg s.value ≤ e (activeLoss (j+1:ℕ))*C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left s.projected (e_pos _).le)
  unfold Law.avg LateSlice.value
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  conv_rhs => rw [mul_left_comm, mul_sum (s.sites i)]
  apply mul_le_mul_of_nonneg_left _ (l.nonneg i hi)
  apply sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_right
    (late_event _ _ (s.late i hi x hx)) (s.nonneg i hi x hx)

def rawStrip (l : Law) {μ : ℝ} (r : Records lateSlope μ) (j : ℕ) : ℝ :=
   l.moment * ((3:ℝ)^c₀)^21 * ((d c₀-1)/(2*c₀)) * r.delta j

theorem strip_sum (l : Law) {μ : ℝ} (r : Records lateSlope μ)
    (s : ∀ j, LateSlice l j (rawStrip l r j))
    {f : ℕ → ℝ} (hf : ∀ i ∈ l.events, f i ≤ ∑ j ∈ range 8980, (s j).value i) :
    l.avg f ≤ initialCharge l.moment r := by
  refine (l.mono hf).trans ?_
  rw [l.sum_over]
  refine (sum_le_sum (fun j _ => (s j).bound)).trans_eq ?_
  rw [initialCharge,mul_sum]
  exact sum_congr rfl fun j _ => by unfold rawStrip;ring

#print axioms LocalTurn.done
#print axioms strip_sum

/-- One block in the descent verification. When the odd part at its
end is still high, its log loss pays for the full odd count. -/
def BlockDrop (A F bound : ℕ) (rate : ℝ) : Prop :=
  ∀ x : ℕ, Odd x → 2^A ≤ x → x < F → ∃ i ≤ bound,
    collatzAccel^[i] x < x ∧
    (collatzAccel^[i] x < 2^A ∨ e (i/rate)*(collatzAccel^[i] x : ℝ) ≤ x)

theorem BlockDrop.run {A F bound : ℕ} {rate : ℝ}
    (h : BlockDrop A F bound rate) (x : ℕ) (ho : Odd x) (hl : 2^A ≤ x) (hu : x < F) :
    ∃ j k : ℕ, k ≤ bound ∧ e (j/rate)*(2:ℝ)^A ≤ x ∧
      collatzAccel^[j+k] x < 2^A := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    obtain ⟨i,hi,hx,hd⟩ := h x ho hl hu
    by_cases hsmall : collatzAccel^[i] x < 2^A
    · refine ⟨0,i,hi,?_,by simpa only [zero_add] using hsmall⟩
      simp only [Nat.cast_zero,zero_div,e,Real.rpow_zero,one_mul]
      exact_mod_cast hl
    · obtain ⟨j,k,hk,hcost,hgood⟩ :=
        ih _ hx (odd_iter ho i) (not_lt.mp hsmall) (hx.trans hu)
      refine ⟨i+j,k,hk,?_,?_⟩
      · rw [Nat.cast_add,add_div,e_add,mul_assoc]
        exact (mul_le_mul_of_nonneg_left hcost (e_pos _).le).trans (hd.resolve_left hsmall)
      · rw [show i+j+k = j+k+i by omega,Function.iterate_add_apply]
        exact hgood

theorem BlockDrop.reach {A F bound m : ℕ} {rate L : ℝ}
    (h : BlockDrop A F bound rate) (hpos : 0 < rate) (hf : (F:ℝ) ≤ e L)
    (hcap : (L-A)*rate ≤ (m:ℝ)+1) {x : ℕ} (ho : Odd x) (hu : x < F) :
    ∃ j ≤ m+bound, collatzAccel^[j] x < 2^A := by
  rcases lt_or_ge x (2^A) with hx|hx
  · exact ⟨0,Nat.zero_le _,hx⟩
  obtain ⟨j,k,hk,hprice,hh⟩ := h.run x ho hx hu
  have h1 : e (j/rate+A) < e L := by
    rw [e_add,e_nat]
    exact hprice.trans_lt ((show (x:ℝ) < F by exact_mod_cast hu).trans_le hf)
  have h2 : (j:ℝ)/rate+A < L := lt_of_not_ge fun hn => (not_le_of_gt h1) (e_mono hn)
  have h3 := (div_lt_iff₀ hpos).mp (lt_sub_iff_add_lt.mpr h2)
  have h4 : j < m + 1 := by exact_mod_cast (h3.trans_le hcap)
  exact ⟨j+k,by omega,hh⟩

structure LowCertificates : Prop where
  small : ∀ z : ℕ, Odd z → z < 2^26 → ∃ i ≤ 357, collatzAccel^[i] z = 1
  mid : BlockDrop 26 (2^32) 301 (5400/41)
  high : BlockDrop 32 (3^23) 469 2182

theorem LowCertificates.low (h : LowCertificates) : Low := by
  have h₃ : (3:ℝ) ≤ e 1.585 := by
    unfold e
    apply power_bottom 317 200 <;> norm_num
  have hF : ((3^23:ℕ):ℝ) ≤ e (1.585*23) := by
    have h' := pow_le_pow_left₀ (by norm_num : 0 ≤ (3:ℝ)) h₃ 23
    have he : e (1.585*23) = (e 1.585)^23 := by
      unfold e
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
      norm_num
    rw [he]
    exact_mod_cast h'
  have hm : ((2^32:ℕ):ℝ) ≤ e 32 := by
    have hh := e_nat 32
    norm_num at hh ⊢
    exact hh.ge
  intro z ho hz
  obtain ⟨a,ha,hx⟩ := h.high.reach (m:=9720) (by norm_num) hF (by norm_num) ho hz
  obtain ⟨b,hb,hy⟩ := h.mid.reach (m:=790) (by norm_num) hm (by norm_num) (odd_iter ho a) hx
  obtain ⟨c,hc,he⟩ := h.small _ (odd_iter (odd_iter ho a) b) hy
  exact ⟨c+b+a,by omega,by rw [Function.iterate_add_apply,Function.iterate_add_apply,he]⟩

#print axioms LowCertificates.low

/-- An inverse word permutes the next trit via its halving exponent.
The constant t accounts for the carry from the already known trits. -/
theorem fresh (p : ℕ → ℝ) (t s : ℕ) (h : ∑ j ∈ range 3, p j ^16 ≤ 3) :
    ∑ j ∈ range 3, p ((t+2^s*j)%3)^16 ≤ 3 := by
  have hs : 2^s%3=1 ∨ 2^s%3=2 := by
    induction s with
    | zero => decide
    | succ s ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with ih|ih <;> rw [ih] <;> decide
  have ht : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  have hu : (t+2^s*1)%3=(t%3+2^s%3)%3 := by rw [mul_one,Nat.add_mod]
  have hv : (t+2^s*2)%3=(t%3+(2^s%3*2)%3)%3 := by
    rw [Nat.add_mod,Nat.mul_mod (2^s) 2]
  have hw : (t+2^s*0)%3=t%3 := by simp
  simp only [sum_range_succ,sum_range_zero,zero_add] at h ⊢
  rw [hu,hv,hw]
  rcases hs with hs|hs <;> rcases ht with ht|ht|ht <;>
    norm_num [ht,hs] <;> linarith only [h]

/-- Build a release from the actual three-lift inequality at every prefix. -/
def tritRelease {before after : ℝ} (I : Finset ℕ)
    (coeff : ℕ → ℝ) (p : ℕ → ℕ → ℝ) (carry date : ℕ → ℕ)
    (coeff_nonneg : ∀ x ∈ I, 0 ≤ coeff x)
    (gate : ∀ x ∈ I, ∑ j ∈ range 3, p x j ^16 ≤ 3)
    (prior : before = ∑ x ∈ I, coeff x)
    (next : after = ∑ x ∈ I, coeff x * (∑ j ∈ range 3,
      p x ((carry x + 2^(date x)*j)%3)^16) / 3) : Release before after :=
  ⟨I,coeff,(fun x j => p x ((carry x+2^(date x)*j)%3)),coeff_nonneg,
    fun x hx => fresh (p x) (carry x) (date x) (gate x hx),prior,next⟩

/-- The inverse edge loses nothing in the physical affine correction. -/
theorem edge_scale {x y b a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < b) (ha : 0 ≤ a) (he : 3*y + 1 = b*x) :
    x^(-a)*(3/b)^a ≤ y^(-a) := by
  have h : 3/b/x ≤ 1/y := by
    rw [div_le_div_iff₀ hx hy,← mul_div_right_comm,div_le_iff₀ hb]
    linarith only [he]
  have h' := Real.rpow_le_rpow (by positivity : 0 ≤ 3/b/x) h ha
  rw [Real.div_rpow (by positivity) hx.le,Real.div_rpow zero_le_one hy.le,
     Real.one_rpow] at h'
  rw [Real.rpow_neg hx.le,Real.rpow_neg hy.le,inv_mul_eq_div,← one_div (y^a)]
  exact h'

theorem switch_hinge {ρ y z b : ℝ} (hr : 1 ≤ ρ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hb : 0 < b) (eq : b = y^16*z) :
    max 0 (1-ρ*y) ≤ z / (44 * ρ^16 * b) := by
  have hr0 := zero_lt_one.trans_le hr
  refine max_le (by positivity) ?_
  rw [le_div_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_right (Clipped.hinge (ρ*y) (by positivity)) hz
  rw [mul_pow,one_mul] at hu
  rw [eq]
  linarith only [hu]

theorem clipped_switch {ρ : ℝ} (hr : 1 ≤ ρ) (m y z b : ℕ → ℝ) (n : ℕ)
    (base : m 0 = 1) (step : ∀ i < n, m (i+1) = min (m i) (y i))
    (hy : ∀ i < n, 0 ≤ y i) (hz : ∀ i < n, 0 ≤ z i)
    (hb : ∀ i < n, 0 < b i) (ratio : ∀ i < n, b i = y i ^16 * z i) :
    max 0 (1-ρ*m n) ≤ ∑ i ∈ range n, z i/(44*ρ^16*b i) := by
  induction n with
  | zero =>
    rw [base,mul_one,sum_range_zero]
    exact max_le le_rfl (sub_nonpos.mpr hr)
  | succ n ih =>
    rw [step n (by omega),sum_range_succ]
    have h1 := ih (fun i hi => step i (by omega)) (fun i hi => hy i (by omega))
      (fun i hi => hz i (by omega)) (fun i hi => hb i (by omega))
      (fun i hi => ratio i (by omega))
    have h2 := switch_hinge hr (hy n (by omega)) (hz n (by omega))
      (hb n (by omega)) (ratio n (by omega))
    rcases le_total (m n) (y n) with h|h
    · rw [min_eq_left h]
      exact h1.trans (le_add_of_nonneg_right ((le_max_left _ _).trans h2))
    · rw [min_eq_right h]
      exact h2.trans (le_add_of_nonneg_left ((le_max_left _ _).trans h1))

#print axioms fresh
#print axioms edge_scale
#print axioms clipped_switch

/-- A disintegration by the currently traversed inverse edge and the
remaining history, including its actual one-step normalising factor. -/
structure Dispatch (cost out : ℝ) where
  edges : Finset ℕ
  paths : Finset ℕ
  x : ℝ
  a : ℝ
  V : ℝ
  κ : ℝ
  paid : ℝ
  L : ℝ
  n : ℕ
  gap : ℕ → ℕ
  child : ℕ → ℝ
  nextV : ℕ → ℝ
  p : ℕ → ℕ → ℝ
  f : ℕ → ℕ → ℕ → ℝ
  g : ℕ → ℕ → ℕ → ℝ
  xp : 0 < x
  ap : 0 ≤ a
  vp : 0 < V
  lp : 0 < L
  paidp : 0 ≤ paid
  edge : ∀ i ∈ edges, 3*child i+1 = (2:ℝ)^(gap i)*x
  positive : ∀ i ∈ edges, 0 < child i ∧ 0 ≤ nextV i
  prob : ∀ i ∈ edges, ∀ j ∈ paths, 0 ≤ p i j
  split : ∀ i ∈ edges, ∀ j ∈ paths, ∀ k ≤ n,
    f i j (k+1) = L/(e κ*V)*g i j k
  terminal : ∀ i ∈ edges, 0 ≤ ∑ j ∈ paths, p i j * Clipped.clip (g i j) n
  tip : cost ≤ ∑ i ∈ edges,
      (paid*x^(-a)*V*(((3:ℝ)/2^(gap i))^a*nextV i/L)) *
        ∑ j ∈ paths, p i j * Clipped.clip (f i j) (n+1)
  outgo : (∑ i ∈ edges,
      (paid/e κ*child i^(-a)*nextV i) *
        ∑ j ∈ paths, p i j * Clipped.clip (g i j) n) ≤ out

theorem Dispatch.bound {cost out : ℝ} (w : Dispatch cost out) : cost ≤ out := by
  let c := fun i => w.paid*w.x^(-w.a)*w.V*
    (((3:ℝ)/2^(w.gap i))^w.a*w.nextV i/w.L)
  let d' := fun i => w.paid/e w.κ *
    (w.x^(-w.a)*(3/2^(w.gap i))^w.a)*w.nextV i
  have hk := e_pos w.κ
  have hL := w.lp
  have hV := w.vp
  have hx := w.xp
  have hc := w.paidp
  have hs : (∑ i ∈ w.edges, c i *
      ∑ j ∈ w.paths, w.p i j * Clipped.clip (w.f i j) (w.n+1)) ≤
      ∑ i ∈ w.edges, d' i *
        ∑ j ∈ w.paths, w.p i j * Clipped.clip (w.g i j) w.n := by
    apply Clipped.split w.edges w.paths w.f w.g w.n
      (fun _ => w.L/(e w.κ*w.V)) c d' w.p
    · intro _ _;positivity
    · intro i hi
      have hu := (w.positive i hi).2
      unfold c;positivity
    · exact w.prob
    · exact w.split
    · intro i _
      unfold c d'
      field_simp
  refine w.tip.trans (hs.trans (le_trans ?_ w.outgo))
  apply sum_le_sum
  intro i hi
  obtain ⟨hy,hv⟩ := w.positive i hi
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (edge_scale hx hy (by positivity : 0 < (2:ℝ)^(w.gap i)) w.ap (w.edge i hi))
        (div_nonneg hc hk.le)) hv) (w.terminal i hi)

/-- Each network is assembled from the forward owner map and its
edge/path disintegrations, before any signed sum is taken. -/
structure LocalFlow (S : Finset ℕ) (v : ℕ → ℝ) where
  sites : Finset ℕ
  due : ℕ → ℝ
  signed : ℕ → ℝ
  loss : ℕ → ℝ
  flow : ℕ → ℕ → ℝ
  high : ℕ → ℕ → ℝ
  owner : ℕ → ℕ
  budget : ∀ x ∈ sites, signed x + (∑ i ∈ sites, flow i x) ≤ due x + loss x
  move : ∀ x ∈ sites, Dispatch (due x) ((∑ i ∈ sites, flow x i) + ∑ y ∈ S, high x y)
  unique : ∀ y ∈ S, owner y ∈ sites ∧ ∀ x ∈ sites, x ≠ owner y → high x y = 0
  crossing : ∀ y ∈ S, Discharge y (v y) (high (owner y) y)

def LocalFlow.done {S : Finset ℕ} {v : ℕ → ℝ} (f : LocalFlow S v) : Flow S v :=
  ⟨f.sites,f.due,f.signed,f.loss,f.flow,f.high,f.owner,f.budget,
   fun x hx => (f.move x hx).bound,f.unique,f.crossing⟩

structure Ages (b charge : ℝ) where
  dates : Finset ℕ
  cost : ℕ → ℝ
  reverseDate : ℕ → ℕ
  within : ∀ x ∈ dates, reverseDate x < 135920
  distinct : Set.InjOn reverseDate dates
  law : ∀ j ∈ dates, cost j ≤ e (b-0.437705*(reverseDate j))
  sum : charge ≤ ∑ j ∈ dates, cost j

theorem Ages.bound {b cost : ℝ} (h : Ages b cost) : cost ≤ unpaid b 135920 := by
  refine h.sum.trans ((sum_le_sum h.law).trans ?_)
  unfold unpaid
  let price := fun j : ℕ => e (b-0.437705*j)
  have hs : h.dates.image h.reverseDate ⊆ range 135920 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (h.within i hi)
  calc
    _ = ∑ j ∈ h.dates.image h.reverseDate, price j :=
      (sum_image (f:=price) h.distinct).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (e_pos _).le)

variable {S : Finset ℕ} {pay v : ℕ → ℝ}

/-- A lower-level alternative to Construction. No final or stage net
amount is among its inputs. -/
structure Physical (S : Finset ℕ) (pay v : ℕ → ℝ) where
  low : LowCertificates
  origins : ∀ x ∈ S, Origin x
  vmin : ∀ x ∈ S, 1/64 ≤ v x
  payEq : ∀ x ∈ S, pay x = cap x (v x)
  law : Law
  step : ℕ → LocalFlow S v
  mean : ℝ
  raw : (4727783172326704:ℝ)*(1+e c₀/2) ≤ mean*3^21*1140162560
  records : Records lateSlope mean
  opening : ℕ → ℝ
  early : ℕ → ℝ
  direct : ℕ → ℝ
  t₁ : Later
  t₂ : Later
  t₃ : Later
  signed : initialSignal mean law.moment ≤
      law.avg (fun i => ∑ x ∈ (step i).sites, (step i).signed x)
  debit : ∀ i ∈ law.events, (∑ x ∈ (step i).sites, (step i).loss x) ≤
      opening i + early i + direct i + t₁.total i + t₂.total i + t₃.total i
  lost : ∀ j, LateSlice law j (rawStrip law records j)
  project : ∀ i ∈ law.events, opening i ≤ ∑ j ∈ range 8980, (lost j).value i
  earlyByH : ℕ → ℕ → ℝ
  short0 : ∀ i ∈ law.events, early i ≤ ∑ j ∈ range 8980, earlyByH i j
  shortAge : ∀ i ∈ law.events, ∀ j < 8980, Ages (earlyExp (j+1:ℕ)) (earlyByH i j)
  fast0 : ∀ i ∈ law.events, Ages fast₀ (direct i)
  turn1 : LocalTurn law first t₁
  turn2 : LocalTurn law second t₂
  turn3 : LocalTurn law third t₃

theorem Physical.valid (a : Physical S pay v) : Construction S pay v := by
  refine ⟨⟨a.low.low,a.origins,a.vmin,a.payEq,a.law,fun i => (a.step i).done,
    a.mean,a.raw,a.records,a.opening,a.early,a.direct,a.t₁,a.t₂,a.t₃,
    a.signed,a.debit,strip_sum a.law a.records a.lost a.project,
    a.law.uniform _ _ ?_,a.law.uniform _ _ (fun i hi => (a.fast0 i hi).bound),
    a.turn1.done first_ok,a.turn2.done second_ok,a.turn3.done third_ok⟩⟩
  intro i hi
  exact (a.short0 i hi).trans (sum_le_sum fun j hj =>
    (a.shortAge i hi j (mem_range.mp hj)).bound)

theorem physical_crossings (a : Physical S pay v) : Crossings S pay v :=
  crossings a.valid

#print axioms Dispatch.bound
#print axioms physical_crossings

end
end CollatzLocal.Narrow.DensityRoute.Port.Source
end
