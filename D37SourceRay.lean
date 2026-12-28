module
public import D37SourcePhysical
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Discrete threshold averaging, with exact dyadic and triadic identities.
All summations over halving counts can then start from a single positive
annulus per low-bit prefix. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source
open Finset Filter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Ray

def r (t : ℝ) : ℝ := t^(c₀-1)
def p (t : ℝ) : ℝ := 10*t^c₀

theorem r_pos {t : ℝ} (ht : 0 < t) : 0 < r t := by unfold r;positivity

theorem r_dec {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : r t ≤ r s :=
  Real.rpow_le_rpow_of_nonpos hs hst (by norm_num [c₀])

theorem r_mul {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    r s*r t = r (s*t) := (Real.mul_rpow hs.le ht.le).symm

theorem p_inc {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : p s ≤ p t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hst (by norm_num [c₀])) (by norm_num)

theorem tangent {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    p t ≤ p s + (t-s)/2*r s := by
  have h := rpow_one_add_le_one_add_mul_self
      (show -1 ≤ t/s-1 by linarith only [div_pos ht hs])
      (by norm_num [c₀] : (0:ℝ) ≤ c₀) (by norm_num [c₀] : c₀ ≤ 1)
  rw [show 1+(t/s-1) = t/s by ring, Real.div_rpow ht.le hs.le,
    div_le_iff₀ (by positivity)] at h
  unfold p r
  rw [Real.rpow_sub_one hs.ne']
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 10)).trans_eq ?_
  unfold c₀;field_simp;ring

/-- The sequence of right-hand sums whose limit gives the primitive. -/
def approximant (x : ℝ) : ℕ → ℝ
  | 0 => p x
  | n+1 => approximant (x+2) n-r (x+2)

def G (t : ℝ) : ℝ := sSup (Set.range (approximant t))

theorem bounds {x : ℝ} (hx : 0 < x) (n : ℕ) :
    p x ≤ approximant x n ∧ approximant x n ≤ p x+r x := by
  induction n generalizing x with
  | zero =>
    rw [approximant];exact ⟨le_rfl,le_add_of_nonneg_right (r_pos hx).le⟩
  | succ n ih =>
    have hx' : 0 < x+2 := by linarith only [hx]
    obtain ⟨ha,hb⟩ := ih hx'
    rw [approximant]
    constructor
    · linarith only [ha,tangent hx' hx]
    · linarith only [hb,tangent hx hx']

theorem bounded {x : ℝ} (hx : 0 < x) : BddAbove (Set.range (approximant x)) := by
  refine ⟨p x+r x,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (bounds hx n).2

theorem le_G {x : ℝ} (hx : 0 < x) (n : ℕ) : approximant x n ≤ G x :=
  le_csSup (bounded hx) (Set.mem_range_self n)

theorem lower {x : ℝ} (hx : 0 < x) : p x ≤ G x := by
  simpa only [approximant] using le_G hx 0

theorem upper {x : ℝ} (hx : 0 < x) : G x ≤ p x+r x := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n,rfl⟩
  exact (bounds hx n).2

theorem step {x : ℝ} (hx : 0 < x) : G (x+2) = G x + r (x+2) := by
  have hx' : 0 < x+2 := by linarith only [hx]
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n,rfl⟩
    have hk := le_G hx (n+1)
    rw [approximant] at hk
    exact sub_le_iff_le_add.mp hk
  · rw [← le_sub_iff_add_le]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n,rfl⟩
    cases n with
    | zero =>
      rw [approximant]
      linarith only [lower hx',tangent hx' hx]
    | succ n => rw [approximant];exact sub_le_sub (le_G hx' n) le_rfl

theorem inc {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : G s ≤ G t := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨n,rfl⟩
  refine le_trans ?_ (le_G (hs.trans_le hst) n)
  induction n generalizing s t with
  | zero => exact p_inc hs hst
  | succ n ih =>
    have h : 0 < s+2 := by linarith only [hs]
    have h' : s+2 ≤ t+2 := by linarith only [hst]
    rw [approximant,approximant]
    exact sub_le_sub (ih h h') (r_dec h h')

/-- Discrete antiderivative comparison at any displacement of at most four. -/
theorem close {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ s+4) :
    p s ≤ G t ∧ G t ≤ p s+3*r s := by
  have ht' : 0 < t := hs.trans_le hst
  have hd : (t-s)/2*r s ≤ 2*r s :=
    mul_le_mul_of_nonneg_right (by linarith only [ht]) (r_pos hs).le
  exact ⟨(p_inc hs hst).trans (lower ht'), by
    linarith only [upper ht',tangent hs ht',hd,r_dec hs hst]⟩

theorem scaling {t k : ℝ} (ht : 0 < t) (hk : 0 < k) :
    k*r k*p (t/k) = p t ∧ k*r k*r (t/k) = k*r t := by
  constructor
  · unfold r p
    rw [Real.rpow_sub_one hk.ne',Real.div_rpow ht.le hk.le]
    have hp : 0 < k^c₀ := by positivity
    field_simp
  · rw [mul_assoc,r_mul hk (by positivity),mul_div_cancel₀ _ hk.ne']

theorem close_scaled {s t k : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ s+4)
    (hk : 0 < k) (hk' : k ≤ 3) :
    p s ≤ k*r k*G (t/k) ∧ k*r k*G (t/k) ≤ p s+5*r s := by
  have ht' : 0 < t := hs.trans_le hst
  have hab : 0 < t/k := by positivity
  have hp : 0 < k*r k := mul_pos hk (r_pos hk)
  obtain ⟨h₁,h₂⟩ := scaling ht' hk
  have ht'' := mul_le_mul_of_nonneg_left (upper hab) hp.le
  rw [mul_add,h₁,h₂] at ht''
  have h : k*r t ≤ 3*r s := mul_le_mul hk' (r_dec hs hst) (r_pos ht').le (by norm_num)
  have hd : (t-s)/2*r s ≤ 2*r s :=
    mul_le_mul_of_nonneg_right (by linarith only [ht]) (r_pos hs).le
  exact ⟨(p_inc hs hst).trans (h₁.ge.trans
    (mul_le_mul_of_nonneg_left (lower hab) hp.le)),
    by linarith only [tangent hs ht',ht'',h,hd]⟩

theorem periodic_zero {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ)
    (period : ∀ t, a ≤ t → F (t+2) = F t)
    (small : ∀ t, a ≤ t → |F t| ≤ 40*r t)
    {x : ℝ} (hx : a ≤ x) : F x = 0 := by
  by_contra hn
  have hp : 0 < |F x|/40 := by have h := abs_pos.mpr hn;positivity
  have ht := (tendsto_order.1 (tendsto_rpow_neg_atTop
    (by norm_num [c₀] : 0 < 1-c₀))).2 _ hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  obtain ⟨n,hn'⟩ := exists_nat_gt N
  have hc (m : ℕ) : F (x+2*(m:ℝ)) = F x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add,Nat.cast_one,show x+2*((m:ℝ)+1)=x+2*m+2 by ring,
        period _ (by linarith only [hx,Nat.cast_nonneg (α:=ℝ) m]),ih]
  have h1 := small (x+2*(n:ℝ)) (by linarith only [hx,Nat.cast_nonneg (α:=ℝ) n])
  have h2 : r (x+2*(n:ℝ)) < |F x|/40 := by
    rw [r,show c₀-1 = -(1-c₀) by ring]
    exact hN _ (by linarith only [ha,hx,hn',Nat.cast_nonneg (α:=ℝ) n])
  rw [hc] at h1
  linarith only [h1,h2]

#print axioms step
#print axioms periodic_zero

end Ray

namespace Ray

/-- Exact refinement of one ray into the two finer rays with twice the stride. -/
theorem binary {x : ℝ} (hx : 2 ≤ x) :
    G (x+2) = r 2 * (G (x/2)+G ((x+2)/2)) := by
  let F := fun t : ℝ => G (t+2) - r 2 * (G (t/2)+G ((t+2)/2))
  apply sub_eq_zero.mp
  refine periodic_zero (a:=2) (by norm_num) F ?_ ?_ hx
  · intro t ht
    dsimp only [F]
    rw [step (show 0 < t+2 by linarith only [ht]),
      show (t+2+2)/2 = t/2+2 by ring,step (show 0 < t/2 by linarith only [ht])]
    have h := r_mul (show (0:ℝ)<2 by norm_num)
      (show 0 < t/2+2 by linarith only [ht])
    rw [show 2*(t/2+2) = t+2+2 by ring] at h
    linarith only [h]
  · intro t ht
    have h0 : 0 < t := by linarith only [ht]
    obtain ⟨a,b⟩ := close (t:=t+2) h0 (by linarith) (by linarith)
    obtain ⟨c,d⟩ := close_scaled h0 le_rfl (by linarith)
      (by norm_num : (0:ℝ)<2) (by norm_num)
    obtain ⟨e',f⟩ := close_scaled (t:=t+2) h0 (by linarith) (by linarith)
      (by norm_num : (0:ℝ)<2) (by norm_num)
    unfold F
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d,e',f,r_pos h0]

theorem ternary {x : ℝ} (hx : 3 ≤ x) :
    G (x+4) = r 3 * (G (x/3)+G ((x+2)/3)+G ((x+4)/3)) := by
  let F := fun t : ℝ => G (t+4) - r 3 * (G (t/3)+G ((t+2)/3)+G ((t+4)/3))
  apply sub_eq_zero.mp
  refine periodic_zero (a:=3) (by norm_num) F ?_ ?_ hx
  · intro t ht
    dsimp only [F]
    rw [show t+2+4 = t+4+2 by ring,step (show 0 < t+4 by linarith only [ht]),
      show (t+4+2)/3 = t/3+2 by ring,step (show 0 < t/3 by linarith only [ht]),
      show t+2+2 = t+4 by ring]
    have h := r_mul (show (0:ℝ)<3 by norm_num)
      (show 0 < t/3+2 by linarith only [ht])
    rw [show 3*(t/3+2) = t+4+2 by ring] at h
    linarith only [h]
  · intro t ht
    have h0 : 0 < t := by linarith only [ht]
    obtain ⟨a,b⟩ := close (t:=t+4) h0 (by linarith) le_rfl
    obtain ⟨c,d⟩ := close_scaled h0 le_rfl (by linarith)
      (by norm_num : (0:ℝ)<3) le_rfl
    obtain ⟨e',f⟩ := close_scaled (t:=t+2) h0 (by linarith) (by linarith)
      (by norm_num : (0:ℝ)<3) le_rfl
    obtain ⟨g,h⟩ := close_scaled (t:=t+4) h0 (by linarith) le_rfl
      (by norm_num : (0:ℝ)<3) le_rfl
    unfold F
    rw [abs_le]
    constructor <;> linarith only [a,b,c,d,e',f,g,h,r_pos h0]

def F (t : ℝ) := (G t - G 1)/r t

theorem F₁ : F 1 = 0 := by rw [F,sub_self,zero_div]
theorem F₃ : F 3 = 1 := by
  have h := step (show (0:ℝ)<1 by norm_num)
  norm_num at h
  rw [F,h,add_sub_cancel_left,div_self (r_pos (by norm_num : (0:ℝ)<3)).ne']

theorem F_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : F s ≤ F t := by
  have h : 0 < s := zero_lt_one.trans_le hs
  exact div_le_div₀ (sub_nonneg.mpr (inc zero_lt_one (hs.trans hst)))
    (sub_le_sub (inc h hst) le_rfl)
    (r_pos (h.trans_le hst)) (r_dec h hst)

theorem F_lower {t : ℝ} (ht : 1 ≤ t) : 0 ≤ F t :=
  F₁.ge.trans (F_mono le_rfl ht)

theorem F_upper {t : ℝ} (ht : 1 ≤ t) (h : t ≤ 3) : F t ≤ 1 :=
  (F_mono ht h).trans_eq F₃

theorem pay {t : ℝ} (h : 0 < t) : r t * F t = G t-G 1 := by
  rw [F,mul_div_cancel₀ _ (r_pos h).ne']

theorem splitpay {k t : ℝ} (hk : 0 < k) (ht : 0 < t) :
    r t * F (t/k) = r k * (G (t/k)-G 1) := by
  rw [← pay (div_pos ht hk),← mul_assoc,r_mul hk (div_pos ht hk),mul_div_cancel₀ _ hk.ne']

/-- For a class with first scaled odd point s in [1,2] exactly three
positions can contribute to the doubled strip. -/
theorem double_first {s : ℝ} (hs : 1 ≤ s) (_ht : s ≤ 2) :
    r s*F s + r (s+2)*(1-F ((s+2)/2)) + r (s+4)*(1-F ((s+4)/2)) =
      G 1 * (e c₀-1) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hq : 0 < s+2 := by linarith only [hs]
  have hr : 0 < s+4 := by linarith only [hs]
  have h₁ := binary (x:=s+2) (by linarith only [hs])
  have h₂ := step hq
  rw [show s+2+2 = s+4 by ring] at h₁ h₂
  have hr' : 2*r 2 = e c₀ := by
    rw [r,Real.rpow_sub_one (by norm_num : (2:ℝ)≠0),e];ring
  rw [pay hp,mul_sub,mul_sub,splitpay (k:=2) (by norm_num) hq,splitpay (k:=2) (by norm_num) hr,← hr']
  linarith only [h₁,h₂,step hp]

/-- For a class with first scaled odd point s in [2,3] exactly two suffice. -/
theorem double_second {s : ℝ} (hs : 2 ≤ s) :
    r s*(F s-F (s/2))+r (s+2)*(1-F ((s+2)/2)) = G 1 * (e c₀-1) := by
  have hp : 0 < s := by linarith only [hs]
  have hq : 0 < s+2 := by linarith only [hs]
  have hr : 2*r 2 = e c₀ := by
    rw [r,Real.rpow_sub_one (by norm_num : (2:ℝ)≠0),e];ring
  rw [mul_sub,mul_sub,pay hp,splitpay (k:=2) (by norm_num) hp,splitpay (k:=2) (by norm_num) hq,← hr]
  linarith only [binary hs,step hp]

theorem triple {s : ℝ} (hs : 1 ≤ s) :
    r s*F s + r (s+2)*(1-F ((s+2)/3)) + r (s+4)*(1-F ((s+4)/3)) +
      r (s+6)*(1-F ((s+6)/3)) = G 1 * ((3:ℝ)^c₀-1) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hq : 0 < s+2 := by linarith only [hs]
  have hr : 0 < s+4 := by linarith only [hs]
  have hu : 0 < s+6 := by linarith only [hs]
  have h₁ := ternary (x:=s+2) (by linarith only [hs])
  have h₂ := step hq
  have h₃ := step hr
  rw [show s+2+2=s+4 by ring,show s+2+4=s+6 by ring] at h₁
  rw [show s+2+2=s+4 by ring] at h₂
  rw [show s+4+2=s+6 by ring] at h₃
  have hr' : 3*r 3 = (3:ℝ)^c₀ := by
    rw [r,Real.rpow_sub_one (by norm_num : (3:ℝ)≠0)];ring
  rw [pay hp,mul_sub,mul_sub,mul_sub,splitpay (k:=3) (by norm_num) hq,
    splitpay (k:=3) (by norm_num) hr,splitpay (k:=3) (by norm_num) hu,← hr']
  linarith only [h₁,h₂,h₃,step hp]

theorem G_bounds : 10.2 ≤ G 1 ∧ G 1 ≤ 11 := by
  have h := le_G (by norm_num : (0:ℝ)<1) 1
  have hu := upper (by norm_num : (0:ℝ)<1)
  rw [approximant,approximant,show (1:ℝ)+2=3 by norm_num,p,r,
      Real.rpow_sub_one (by norm_num : (3:ℝ) ≠ 0)] at h
  rw [p,r,Real.one_rpow,Real.one_rpow] at hu
  exact ⟨by linarith only [h,first_bounds.2.2.1], by linarith only [hu]⟩

#print axioms double_first
#print axioms double_second
#print axioms triple
#print axioms G_bounds

end Ray

namespace Ray

def unitCharge : ℝ := G 1 * (e c₀-1)

theorem geo (n : ℕ) :
    (∑ j ∈ range n, (r 2)^j * unitCharge) =
      G 1 * (d c₀-1) * (1-(r 2)^n) := by
  have he : r 2 = e c₀/2 := Real.rpow_sub_one (by norm_num : (2:ℝ)≠0) _
  have hh : 0 < 2-e c₀ := by linarith only [first_bounds.2.1]
  have h : G 1*(d c₀-1)*(1-r 2) = unitCharge := by
    rw [d,he,unitCharge]
    field_simp;ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ,← h]
    ring

theorem geo_upper (n : ℕ) :
    (∑ j ∈ range n, (r 2)^j * unitCharge) ≤ G 1 * (d c₀-1) := by
  have hp : 0 ≤ G 1 := by linarith only [G_bounds.1]
  have hq : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  rw [geo]
  exact mul_le_of_le_one_right (mul_nonneg hp hq)
    (sub_le_self _ (pow_nonneg (r_pos (by norm_num : (0:ℝ)<2)).le n))

#print axioms geo_upper

end Ray

namespace Ray

/-- The partial sum of a finite distribution matching all CDF values
requested so far. Its current mass is F of the last endpoint. -/
theorem partial_grid (T : Finset ℝ) (hT : ∀ t ∈ T, 1 ≤ t) :
    ∃ (u : ℝ) (n : ℕ) (w cut : ℕ → ℝ),
      1 ≤ u ∧ u ∈ insert 1 T ∧
      (∀ j < n, 0 ≤ w j ∧ 1 ≤ cut j ∧ cut j ≤ u) ∧
      (∑ j ∈ range n, w j) = F u ∧
      (∀ t ∈ T, (∑ j ∈ range n, w j * (if cut j ≤ t then 1 else 0)) = F t) := by
  induction T using Finset.induction_on_max with
  | empty =>
    exact ⟨1,0,fun _ => 0,fun _ => 1,le_rfl,mem_insert_self _ _,
      by simp,by simp [F₁],by simp⟩
  | insert t T ht ih =>
    have ht' := hT t (mem_insert_self _ _)
    obtain ⟨u,n,w,cut,hu,hu',hpos,hmass,hcheck⟩ :=
      ih (fun a ha => hT a (mem_insert_of_mem ha))
    have hub : u ≤ t := by
      rcases mem_insert.mp hu' with rfl|h
      · exact ht'
      · exact (ht _ h).le
    let v := fun j : ℕ => if j=n then F t - F u else w j
    let d' := fun j : ℕ => if j=n then t else cut j
    have hv (j : ℕ) (hj : j ∈ range n) : v j = w j :=
      ite_eq_right (mem_range.mp hj).ne
    have hd (j : ℕ) (hj : j ∈ range n) : d' j = cut j :=
      ite_eq_right (mem_range.mp hj).ne
    have vₙ : v n = F t-F u := ite_eq_left rfl
    have dₙ : d' n = t := ite_eq_left rfl
    have htotal : (∑ j ∈ range (n+1), v j) = F t := by
      rw [sum_range_succ,sum_congr rfl hv,hmass,vₙ];ring
    have hsupport (j : ℕ) (hj : j < n+1) :
        0 ≤ v j ∧ 1 ≤ d' j ∧ d' j ≤ t := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|h
      · rw [hv j (mem_range.mpr h),hd j (mem_range.mpr h)]
        obtain ⟨h₁,h₂,h₃⟩ := hpos j h
        exact ⟨h₁,h₂,h₃.trans hub⟩
      · subst j
        rw [vₙ,dₙ]
        exact ⟨sub_nonneg.mpr (F_mono hu hub),ht',le_rfl⟩
    refine ⟨t,n+1,v,d',ht',mem_insert_of_mem (mem_insert_self _ _),hsupport,htotal,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · refine Eq.trans (sum_congr rfl ?_) htotal
      intro j hj
      rw [ite_eq_left (hsupport j (mem_range.mp hj)).2.2,mul_one]
    · rw [sum_range_succ,dₙ,ite_eq_right (not_le.mpr (ht y hy)),mul_zero,add_zero]
      refine Eq.trans (sum_congr rfl ?_) (hcheck _ hy)
      intro j hj
      rw [hv j hj,hd j hj]

/-- The physical cutoff and the scalar used for pricing are separate.
The marker field of Law carries the coefficient 2*c₀*G(1). -/
structure Grid (T : Finset ℝ) where
  law : Law
  cut : ℕ → ℝ
  support : ∀ i ∈ law.events, 1 ≤ cut i ∧ cut i ≤ 3
  atPoint : ∀ t ∈ T, law.avg (fun i => if cut i ≤ t then 1 else 0) = F t
  marker : law.moment = 2*c₀*G 1

theorem marker_exists :
    ∃ y : ℝ, 2 ≤ y ∧ (1 + y^c₀)/2 = 2*c₀*G 1 := by
  let z := 4*c₀*G 1-1
  have hz : e c₀ ≤ z := by
    have hu : e c₀ ≤ 1035265/10^6 := first_bounds.2.1
    unfold z
    have hl : 1.04 ≤ 4*c₀*G 1-1 := by unfold c₀;linarith only [G_bounds.1]
    exact hu.trans ((by norm_num : (1035265:ℝ)/10^6 ≤ 1.04).trans hl)
  have hp := (e_pos _).trans_le hz
  refine ⟨z^20,?_,?_⟩
  · have h := pow_le_pow_left₀ (e_pos _).le hz 20
    unfold e at h
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h
    norm_num [c₀] at h
    exact h
  · rw [← Real.rpow_natCast,← Real.rpow_mul hp.le,
      show ((20:ℕ):ℝ)*c₀=1 by norm_num [c₀],Real.rpow_one]
    unfold z
    ring

theorem grid_exists (T : Finset ℝ) (hT : ∀ t ∈ T, 1 ≤ t ∧ t ≤ 3) :
    Nonempty (Grid T) := by
  obtain ⟨u,n,w,cut,_,hu,hpos,_,hcheck⟩ :=
    partial_grid (insert 3 T) (by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · norm_num
      · exact (hT _ ht).1)
  obtain ⟨y,hy,he⟩ := marker_exists
  have hub : u ≤ 3 := by
    rcases mem_insert.mp hu with rfl|h
    · norm_num
    rcases mem_insert.mp h with rfl|h
    · exact le_rfl
    exact (hT _ h).2
  have h₁ : (∑ j ∈ range n, w j) = 1 := by
    refine Eq.trans (sum_congr rfl ?_) ((hcheck _ (mem_insert_self _ _)).trans F₃)
    intro j hj
    rw [ite_eq_left ((hpos j (mem_range.mp hj)).2.2.trans hub),mul_one]
  let key := fun j : ℕ => if j < n then j else j-n
  let s := range (n+n)
  let v := fun j : ℕ => w (key j)/2
  let price := fun j : ℕ => if j < n then (1:ℝ) else y
  have hk (j : ℕ) (hj : j ∈ s) : key j < n := by
    have hu' : j < n+n := mem_range.mp hj
    unfold key;split <;> omega
  have split_sum (f : ℕ → ℝ → ℝ) :
      (∑ j ∈ s, v j*f (key j) (price j)) =
        (∑ j ∈ range n, w j*f j 1)/2 + (∑ j ∈ range n, w j*f j y)/2 := by
    rw [show s = range (n+n) from rfl,sum_range_add, sum_div, sum_div]
    refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro j hj
      simp only [v,key,price,ite_eq_left (mem_range.mp hj)]
      ring
    · intro j _
      simp only [v,key,price,ite_eq_right (show ¬ n+j<n by omega),Nat.add_sub_cancel_left]
      ring
  have vpos (j : ℕ) (hj : j ∈ s) : 0 ≤ v j :=
    div_nonneg (hpos _ (hk j hj)).1 (by norm_num)
  have vtotal : (∑ j ∈ s, v j) = 1 := by
    have h := split_sum (fun _ _ => 1)
    simp only [mul_one,h₁] at h
    exact h.trans (by norm_num)
  have ppos (j : ℕ) (_hj : j ∈ s) : 1 ≤ price j := by
    unfold price;split
    · exact le_rfl
    · linarith only [hy]
  have phalf : (1:ℝ)/6 ≤ ∑ i ∈ s, v i * (if 2 ≤ price i then 1 else 0) := by
    have h := split_sum (fun _ b => if 2 ≤ b then 1 else 0)
    rw [h]
    norm_num [hy,h₁]
  let l : Law := ⟨s,v,price,vpos,vtotal,ppos,phalf⟩
  refine ⟨⟨l,fun i => cut (key i),?_,?_,?_⟩⟩
  · intro j hj
    obtain ⟨-,h,h'⟩ := hpos _ (hk j hj)
    exact ⟨h,h'.trans hub⟩
  · intro t ht
    have h := split_sum (fun i _ => if cut i ≤ t then 1 else 0)
    rw [hcheck _ (mem_insert_of_mem ht)] at h
    exact h.trans (by ring)
  · have h := split_sum (fun _ b => b^c₀)
    simp only [Real.one_rpow,mul_one,← sum_mul,h₁,one_mul] at h
    exact h.trans (by linarith only [he])

#print axioms grid_exists

end Ray

namespace Ray

variable {T : Finset ℝ}

def Grid.cdf (g : Grid T) (t : ℝ) := g.law.avg (fun i => if g.cut i ≤ t then 1 else 0)

theorem Grid.cdf_high (g : Grid T) {t : ℝ} (ht : 3 ≤ t) : g.cdf t = 1 := by
  refine Eq.trans (sum_congr rfl ?_) g.law.total
  intro j hj
  simp only [ite_eq_left ((g.support _ hj).2.trans ht),mul_one]

theorem Grid.cdf_low (g : Grid T) {t : ℝ} (ht : t < 1) : g.cdf t = 0 := by
  refine sum_eq_zero ?_
  intro j hj
  simp only [ite_eq_right (not_le.mpr (ht.trans_le (g.support _ hj).1)),mul_zero]

theorem Grid.cdf_mono (g : Grid T) {s t : ℝ} (h : s ≤ t) : g.cdf s ≤ g.cdf t := by
  refine g.law.mono ?_
  intro j _
  by_cases u : g.cut j ≤ s
  · rw [ite_eq_left u,ite_eq_left (u.trans h)]
  · rw [ite_eq_right u]
    split <;> norm_num

def Knows (T : Finset ℝ) (t : ℝ) : Prop := 1 ≤ t → t ≤ 3 → t ∈ T

/-- The scaled first point belongs to [1,3). No threshold data outside
that interval is needed. -/
structure Phase (T : Finset ℝ) (k : ℕ) where
  s : ℝ
  lo : 1 ≤ s
  hi : s < 3
  initial : s ∈ T
  needed : ∀ i : ℕ, i ≤ k → Knows T ((s+2*i)/k)

def strip (g : Grid T) (s c k : ℝ) : ℝ :=
  s^(c-1) * (g.cdf s-g.cdf (s/k))

def Phase.layer {k : ℕ} (a : Phase T k) (g : Grid T) (c : ℝ) : ℝ :=
  ∑ i ∈ range (k+1), strip g (a.s+2*i) c k

theorem Phase.dyadic (a : Phase T 2) (g : Grid T) : a.layer g c₀ = unitCharge := by
  have h₀ : g.cdf a.s = F a.s := g.atPoint _ a.initial
  have hl := a.lo
  have hh := a.hi
  have h₁ : g.cdf (a.s+2) = 1 := g.cdf_high (by linarith)
  have h₂ : g.cdf (a.s+4) = 1 := g.cdf_high (by linarith)
  have hu : g.cdf ((a.s+2)/2) = F ((a.s+2)/2) := by
    have h := a.needed 1 (by decide)
    norm_num [Knows] at h
    exact g.atPoint _ (h (by linarith) (by linarith))
  unfold layer strip
  norm_num [sum_range_succ]
  rw [h₀,h₁,h₂,hu]
  rcases lt_or_ge a.s 2 with h|h
  · have hv : g.cdf ((a.s+4)/2) = F ((a.s+4)/2) := by
      have h' := a.needed 2 (by decide)
      norm_num [Knows] at h'
      exact g.atPoint _ (h' (by linarith) (by linarith))
    rw [hv,g.cdf_low (show a.s/2 < 1 by linarith),sub_zero]
    exact double_first hl h.le
  · have hv : g.cdf (a.s/2) = F (a.s/2) := by
      have h' := a.needed 0 (by decide)
      norm_num [Knows] at h'
      exact g.atPoint _ (h' (by linarith) (by linarith))
    rw [hv,g.cdf_high (show 3 ≤ (a.s+4)/2 by linarith),sub_self,mul_zero,add_zero]
    exact double_second h

theorem Phase.triadic (a : Phase T 3) (g : Grid T) :
    a.layer g c₀ = G 1*((3:ℝ)^c₀-1) := by
  have h₀ : g.cdf a.s = F a.s := g.atPoint _ a.initial
  have hl := a.lo
  have hh := a.hi
  have h₁ : g.cdf (a.s+2) = 1 := g.cdf_high (by linarith)
  have h₂ : g.cdf (a.s+4) = 1 := g.cdf_high (by linarith)
  have h₃ : g.cdf (a.s+6) = 1 := g.cdf_high (by linarith)
  have hu : g.cdf ((a.s+2)/3) = F ((a.s+2)/3) := by
    have h := a.needed 1 (by decide)
    norm_num [Knows] at h
    exact g.atPoint _ (h (by linarith) (by linarith))
  have hv : g.cdf ((a.s+4)/3) = F ((a.s+4)/3) := by
    have h := a.needed 2 (by decide)
    norm_num [Knows] at h
    exact g.atPoint _ (h (by linarith) (by linarith))
  have hw : g.cdf ((a.s+6)/3) = F ((a.s+6)/3) := by
    have h := a.needed 3 (by decide)
    norm_num [Knows] at h
    exact g.atPoint _ (h (by linarith) (by linarith))
  unfold layer strip
  norm_num [sum_range_succ]
  rw [h₀,h₁,h₂,h₃,hu,hv,hw,g.cdf_low (show a.s/3 < 1 by linarith),sub_zero]
  exact triple hl

theorem Phase.later (a : Phase T 2) (g : Grid T)
    {c : ℝ} (hc : c₀ ≤ c) (hu : c ≤ 0.072) :
    a.layer g c ≤ 2 * unitCharge := by
  rw [← a.dyadic g,Phase.layer,Phase.layer,mul_sum]
  apply sum_le_sum
  intro i hi
  have ht : (i:ℝ) ≤ 2 := by exact_mod_cast (show i ≤ 2 from Nat.le_of_lt_succ (mem_range.mp hi))
  have h₀ : 1 ≤ a.s+2*i := by linarith only [a.lo,Nat.cast_nonneg (α:=ℝ) i]
  have h₁ : a.s+2*i ≤ 7 := by linarith only [a.hi,ht]
  have h₂ : (a.s+2*i)^(c-c₀) ≤ 2 := by
    refine le_trans (Real.rpow_le_rpow (zero_le_one.trans h₀) h₁ (sub_nonneg.mpr hc)) ?_
    apply power_top 1 4 <;> norm_num
    unfold c₀
    linarith only [hu]
  have hd : 0 ≤ g.cdf (a.s+2*i)-g.cdf ((a.s+2*i)/2) :=
    sub_nonneg.mpr (g.cdf_mono (by linarith only [h₀]))
  unfold strip
  rw [Nat.cast_ofNat,show c-1=c-c₀+(c₀-1) by ring,
    Real.rpow_add (zero_lt_one.trans_le h₀),mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (mul_nonneg (r_pos (zero_lt_one.trans_le h₀)).le hd)

#print axioms Phase.dyadic
#print axioms Phase.triadic
#print axioms Phase.later

end Ray

namespace Ray

variable {T : Finset ℝ}

theorem avg_sum (l : Law) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    l.avg (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, l.avg (f j) := by
  unfold Law.avg
  simp only [mul_sum]
  rw [sum_comm]

theorem avg_mul (l : Law) (a : ℝ) (f : ℕ → ℝ) :
    l.avg (fun i => a*f i) = a*l.avg f := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_sub (l : Law) (f g : ℕ → ℝ) :
    l.avg (fun i => f i-g i) = l.avg f-l.avg g := by
  simp only [Law.avg,mul_sub,sum_sub_distrib]

def Phase.realized {k : ℕ} (a : Phase T k) (g : Grid T) (c : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (a.s+2*j)^(c-1) *
    ((if g.cut i ≤ a.s+2*j then 1 else 0) -
     (if g.cut i ≤ (a.s+2*j)/k then 1 else 0))

theorem Phase.expected {k : ℕ} (a : Phase T k) (g : Grid T) (c : ℝ) :
    g.law.avg (a.realized g c) = a.layer g c := by
  unfold realized layer strip Grid.cdf
  rw [avg_sum]
  apply sum_congr rfl
  intro j _
  rw [avg_mul,avg_sub]

def mass (g : Grid T) (a : ℕ → Phase T 2) (c : ℝ) (n i : ℕ) : ℝ :=
  ∑ j ∈ range n, (e (c-1))^j * (a j).realized g c i

theorem mass₀ (g : Grid T) (a : ℕ → Phase T 2) (n : ℕ) :
    g.law.avg (mass g a c₀ n) = G 1 * (d c₀-1) * (1-(r 2)^n) := by
  unfold mass
  rw [avg_sum,← geo]
  apply sum_congr rfl
  intro j _
  rw [avg_mul,Phase.expected,Phase.dyadic]
  rfl

theorem ratio {c : ℝ} (h : c ≤ 0.072) : e (c-1) ≤ 3/5 := by
  have h' : 5/3 ≤ e (1-c) := by
    unfold e
    apply power_bottom 3 4 <;> norm_num
    linarith only [h]
  rw [show c-1= -(1-c) by ring,e_neg,inv_le_iff_one_le_mul₀ (e_pos _)]
  linarith only [h']

theorem geo_le {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 3/5) (n : ℕ) :
    ∑ j ∈ range n, q^j ≤ 3 := by
  have h : (∑ j ∈ range n, q^j)+3*q^n ≤ 3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,pow_succ]
      have hn := pow_nonneg hq n
      linarith only [ih,hn,mul_le_mul_of_nonneg_left hu hn]
  linarith only [h,pow_nonneg hq n]

theorem mass_later (g : Grid T) (a : ℕ → Phase T 2) (n : ℕ)
    {c : ℝ} (hc : c₀ ≤ c) (hu : c ≤ 0.072) :
    g.law.avg (mass g a c n) ≤ 9 * (d c-1)/(2*c) := by
  have he : 1.035 ≤ e c :=
    le_trans (le_trans (by norm_num) first_bounds.1) (e_mono hc)
  have hp : 0 < c := lt_of_lt_of_le (by norm_num [c₀]) hc
  have hd : 1.07 ≤ d c := by
    have h₁ : e c ≤ 1.055 := by
      unfold e
      apply power_top 1 13 <;> norm_num
      linarith only [hu]
    unfold d
    rw [le_div_iff₀ (by linarith only [h₁])]
    linarith only [he]
  have h₂ : unitCharge ≤ 0.4 := by
    unfold unitCharge
    have hz : 0 ≤ e c₀-1 := by linarith only [first_bounds.1]
    exact (mul_le_mul_of_nonneg_right G_bounds.2 hz).trans
      (by linarith only [first_bounds.2.1])
  unfold mass
  rw [avg_sum]
  calc
    _ ≤ ∑ j ∈ range n, (e (c-1))^j * 0.8 := by
      apply sum_le_sum
      intro j _
      rw [avg_mul,Phase.expected]
      exact mul_le_mul_of_nonneg_left ((a j).later g hc hu |>.trans
        (by linarith only [h₂])) (pow_nonneg (e_pos _).le _)
    _ ≤ _ := by
      rw [← sum_mul,le_div_iff₀ (by positivity)]
      have h := geo_le (e_pos _).le (ratio hu) n
      have hl := mul_le_mul_of_nonneg_right h hp.le
      linarith only [hl,hu,hd]

/-- The shift coming from the +1 in 3x+1 can affect at most one
site per valuation for each realized threshold. -/
structure Shift (θ : ℝ) where
  sites : Finset ℕ
  date : ℕ → ℕ
  positive : 1 ≤ θ
  miss : ∀ x ∈ sites, (x:ℝ) < 2^(date x+1)*3^21*θ
  touch : ∀ x ∈ sites, 2^(date x+1)*3^21*θ ≤ (x:ℝ)+1/3

theorem Shift.distinct {θ : ℝ} (s : Shift θ) : Set.InjOn s.date s.sites := by
  intro x hx y hy he
  have hx₁ := s.miss _ hx
  have hx₂ := s.touch _ hx
  rw [he] at hx₁ hx₂
  have h₁ : (x:ℝ) < y+1 := by linarith only [hx₁,s.touch _ hy]
  have h₂ : (y:ℝ) < x+1 := by linarith only [hx₂,s.miss _ hy]
  have h₁' : x < y+1 := by exact_mod_cast h₁
  have h₂' : y < x+1 := by exact_mod_cast h₂
  omega

theorem Shift.lower {θ : ℝ} (s : Shift θ) (x : ℕ) (hx : x ∈ s.sites) :
    (2:ℝ)^(s.date x)*3^21 ≤ x := by
  have h₀ := s.touch x hx
  have h₁ := mul_le_mul_of_nonneg_left s.positive
    (by positivity : (0:ℝ) ≤ (2:ℝ)^(s.date x +1)*3^21)
  have h₂ : (1:ℝ) ≤ 2^(s.date x) := one_le_pow₀ (by norm_num)
  rw [pow_succ] at h₀ h₁
  linarith only [h₀,h₁,h₂]

theorem Shift.bound {θ : ℝ} (s : Shift θ) :
    ∑ x ∈ s.sites, r x ≤ 3 * (((3:ℝ)^c₀)^21/3^21) := by
  let W := ((3:ℝ)^c₀)^21/3^21
  have hw : 0 ≤ W := by unfold W;positivity
  have ht : s.sites.image s.date ⊆ range (s.sites.sup s.date + 1) := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hx))
  have h₀ : r 2 ≤ 3/5 := ratio (by norm_num [c₀])
  calc
    _ ≤ ∑ x ∈ s.sites, (r 2)^(s.date x)*W := by
      refine sum_le_sum ?_
      intro x hx
      refine (r_dec (by positivity) (s.lower x hx)).trans_eq ?_
      rw [← r_mul (by positivity) (by positivity)]
      unfold r W
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [Real.rpow_sub_one (by norm_num : (3:ℝ)^21 ≠ 0)]
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),mul_comm ((21:ℕ):ℝ)]
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm ((s.date x:ℕ):ℝ)]
    _ = (∑ j ∈ s.sites.image s.date, (r 2)^j)*W := by
      rw [← sum_mul,sum_image s.distinct]
    _ ≤ _ := by
      have hr := (r_pos (by norm_num : (0:ℝ)<2)).le
      exact mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => pow_nonneg hr _)).trans
          (geo_le hr h₀ _)) hw

#print axioms mass_later
#print axioms Shift.bound

end Ray

namespace Ray

variable {T : Finset ℝ}

def gridScale := ((3:ℝ)^c₀)^21

theorem truncation {μ : ℝ} (hu : μ ≤ 1) (_hp : 0 ≤ μ) :
    μ * gridScale * (G 1*(d c₀-1)*(r 2)^100) + 3*(gridScale/3^21) ≤ shift₀ := by
  have h₀ : 0 ≤ G 1 := by linarith only [G_bounds.1]
  have h₁ : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  have h₂ : G 1*(d c₀-1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right G_bounds.2 h₁).trans
      (by linarith only [d₀_bounds.2])
  have h₃ : (r 2)^100 ≤ 1/(3:ℝ)^21 :=
    (pow_le_pow_left₀ (r_pos (by norm_num : (0:ℝ)<2)).le
      (show r 2 ≤ 3/5 from ratio (by norm_num [c₀])) 100).trans (by norm_num)
  have h₄ : 1 ≤ e (1-c₀) := by
    have h := e_mono (show 0 ≤ 1-c₀ by norm_num [c₀])
    simpa [e] using h
  have h₅ : 1 ≤ d c₀ := by linarith only [d₀_bounds.1]
  have h₆ : 0 ≤ gridScale := by unfold gridScale;positivity
  have h₇ := (r_pos (by norm_num : (0:ℝ)<2)).le
  have h₈ : μ*gridScale*(G 1*(d c₀-1)*(r 2)^100) ≤
      1*gridScale*(1*(1/(3:ℝ)^21)) := by gcongr
  have h₉ : 192/3^22 * gridScale*1*1 ≤ shift₀ := by
    change _ ≤ 192/3^22 * gridScale * e (1-c₀) * d c₀
    gcongr
  linarith only [h₆,h₈,h₉]

/-- A finite source from the first 100 valuations and the threefold
negative strip. Each cut has its own affine shift defect. The profile
weights here have been divided by the trit period. -/
structure Boundary (g : Grid T) (μ : ℝ) (signedMass : ℕ → ℝ) where
  residues : Finset ℕ
  normalized : ℕ → ℝ
  nonneg : ∀ x ∈ residues, 0 ≤ normalized x
  total : ∑ x ∈ residues, normalized x = μ
  cap : μ ≤ 1
  first : ℕ → ℕ → Phase T 2
  negative : ℕ → Phase T 3
  shift : ∀ i ∈ g.law.events, Shift (g.cut i)
  physical : ∀ i, ∀ hi : i ∈ g.law.events,
    gridScale * (∑ x ∈ residues, normalized x *
      (mass g (first x) c₀ 100 i - (negative x).realized g c₀ i)) ≤
      signedMass i + ∑ x ∈ (shift i hi).sites, r x

theorem Boundary.signed {g : Grid T} {μ : ℝ} {signedMass : ℕ → ℝ}
    (b : Boundary g μ signedMass) :
    initialSignal μ g.law.moment ≤ g.law.avg signedMass := by
  let net := G 1*(d c₀-1)*(1-(r 2)^100)-G 1*((3:ℝ)^c₀-1)
  have hm : 0 ≤ μ := (sum_nonneg b.nonneg).trans_eq b.total
  have h₀ : g.law.avg (fun i =>
      gridScale * (∑ x ∈ b.residues, b.normalized x *
        (mass g (b.first x) c₀ 100 i - (b.negative x).realized g c₀ i))) =
      gridScale*(μ*net) := by
    rw [avg_mul,avg_sum]
    congr 1
    refine Eq.trans (sum_congr rfl (g:=fun x => b.normalized x*net) ?_) ?_
    · intro x _
      rw [avg_mul,avg_sub,mass₀,Phase.expected,Phase.triadic]
    · rw [← sum_mul,b.total]
  have h₁ : gridScale*(μ*net) ≤ g.law.avg signedMass + 3*(gridScale/3^21) := by
    rw [← h₀,← g.law.const (3*(gridScale/3^21)),← g.law.add]
    exact g.law.mono (fun i hi =>
      (b.physical i hi).trans (add_le_add le_rfl (b.shift i hi).bound))
  have h₂ := truncation b.cap hm
  rw [initialSignal,g.marker,show 2*c₀ = 1/10 by norm_num [c₀]]
  change μ * (1/10*G 1) * gridScale * (d c₀-(3:ℝ)^c₀) / (1/10) - shift₀ ≤ _
  unfold net at h₁
  linarith only [h₁,h₂]

/-- Arbitrary finite strip covers. Each trit class has a complete dyadic
progression for every date used. The normalized weight is its increment
divided by the full trit period. -/
structure Cover (g : Grid T) (μ c scale : ℝ) (debit : ℕ → ℝ) where
  periods : Finset ℕ
  normalized : ℕ → ℝ
  nonneg : ∀ x ∈ periods, 0 ≤ normalized x
  total : ∑ x ∈ periods, normalized x = μ
  phase : ℕ → ℕ → Phase T 2
  n : ℕ
  pos : 0 ≤ scale
  incident : ∀ i ∈ g.law.events, debit i ≤
    scale * ∑ x ∈ periods, normalized x * mass g (phase x) c n i

theorem Cover.bound {g : Grid T} {μ c scale A : ℝ} {debit : ℕ → ℝ}
    (b : Cover g μ c scale debit) (h : ∀ a : ℕ → Phase T 2,
      g.law.avg (mass g a c b.n) ≤ A) :
    g.law.avg debit ≤ scale*(μ*A) := by
  refine (g.law.mono b.incident).trans ?_
  rw [avg_mul,avg_sum]
  refine mul_le_mul_of_nonneg_left ?_ b.pos
  refine (sum_le_sum (g:=fun i => b.normalized i*A) ?_).trans_eq ?_
  · intro i hi
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (h _) (b.nonneg i hi)
  · rw [← sum_mul,b.total]

theorem Cover.primary {g : Grid T} {μ : ℝ} {debit : ℕ → ℝ}
    (b : Cover g μ c₀ gridScale debit) :
    g.law.avg debit ≤ g.law.moment * ((3:ℝ)^c₀)^21 * ((d c₀-1)/(2*c₀)) * μ := by
  refine (b.bound (A:=G 1*(d c₀-1)) ?_).trans_eq ?_
  · intro a
    rw [mass₀,← geo]
    exact geo_upper _
  · rw [g.marker]
    unfold gridScale c₀
    ring

theorem Cover.later {g : Grid T} {μ c scale : ℝ} {debit : ℕ → ℝ}
    (b : Cover g μ c scale debit) (hc : c₀ ≤ c) (hu : c ≤ 0.072) :
    g.law.avg debit ≤ scale*(μ*(9*(d c-1)/(2*c))) :=
  b.bound fun a => mass_later g a b.n hc hu

#print axioms Boundary.signed
#print axioms Cover.primary
#print axioms Cover.later

end Ray

namespace Ray
variable {T : Finset ℝ}

structure Turn (g : Grid T) (w : Row) (t : Later) where
  records : Records w.slope 1
  drops : ∀ i ∈ g.law.events, Sheet w.prev w.b (e w.t) (t.small i)
  exits : ∀ i ∈ g.law.events, Sheet w.c w.B (3^23) (t.low i)
  active : ∀ i ∈ g.law.events, Switch w (t.replacement i)
  short : ∀ i ∈ g.law.events, Short w (t.short i)
  charge : ℕ → ℕ → ℝ
  cover : ∀ i ∈ g.law.events, t.trit i ≤ ∑ j ∈ range 8980, charge j i
  dyadic : ∀ j < 8980, Cover g (records.delta j) w.c
    (e (1.585*w.c*(j+1:ℕ)-w.B)*(3:ℝ)^(22*w.c)) (charge j)

def Turn.done {g : Grid T} {w : Row} {t : Later} (b : Turn g w t)
    (hw : Admissible w) : LocalTurn g.law w t := by
  refine ⟨b.records,b.drops,b.exits,b.active,b.short,b.charge,b.cover,?_⟩
  intro j hj
  refine ((b.dyadic j hj).later ?_ ?_).trans_eq ?_
  · unfold c₀;linarith only [hw.low,hw.monotone]
  · linarith only [hw.high]
  · ring

structure Increment (g : Grid T) (j : ℕ) (μ : ℝ) where
  sites : ℕ → Finset ℕ
  amount : ℕ → ℕ → ℝ
  age : ℕ → ℕ → ℝ
  nonneg : ∀ i ∈ g.law.events, ∀ x ∈ sites i, 0 ≤ amount i x
  late : ∀ i ∈ g.law.events, ∀ x ∈ sites i, 1.5*(j+1:ℕ)-200 ≤ age i x
  dyadic : Cover g μ c₀ gridScale (fun i => ∑ x ∈ sites i, amount i x)

def Increment.done {g : Grid T} {μ : ℝ} {r₀ : Records lateSlope μ} {j : ℕ}
    (s : Increment g j (r₀.delta j)) : LateSlice g.law j (rawStrip g.law r₀ j) :=
  ⟨s.sites,s.amount,s.age,s.nonneg,s.late,s.dyadic.primary⟩

/-- A source constructor requiring only physical, finite incidences
for the signed boundary and all the trit losses. -/
structure FiniteFlow (S : Finset ℕ) (pay v : ℕ → ℝ) where
  low : LowCertificates
  origins : ∀ x ∈ S, Origin x
  vmin : ∀ x ∈ S, 1/64 ≤ v x
  payEq : ∀ x ∈ S, pay x = cap x (v x)
  knots : Finset ℝ
  grid : Grid knots
  steps : ℕ → LocalFlow S v
  mean : ℝ
  raw : (4727783172326704:ℝ)*(1+e c₀/2) ≤ mean*3^21*1140162560
  records : Records lateSlope mean
  opening : ℕ → ℝ
  early : ℕ → ℝ
  direct : ℕ → ℝ
  t₁ : Later
  t₂ : Later
  t₃ : Later
  boundary : Boundary grid mean (fun i => ∑ x ∈ (steps i).sites, (steps i).signed x)
  debit : ∀ i ∈ grid.law.events, (∑ x ∈ (steps i).sites, (steps i).loss x) ≤
      opening i + early i + direct i + t₁.total i + t₂.total i + t₃.total i
  lost : ∀ j, Increment grid j (records.delta j)
  project : ∀ i ∈ grid.law.events, opening i ≤ ∑ j ∈ range 8980,
    ((lost j).done (r₀:=records)).value i
  earlyByH : ℕ → ℕ → ℝ
  short0 : ∀ i ∈ grid.law.events, early i ≤ ∑ j ∈ range 8980, earlyByH i j
  shortAge : ∀ i ∈ grid.law.events, ∀ j < 8980, Ages (earlyExp (j+1:ℕ)) (earlyByH i j)
  fast0 : ∀ i ∈ grid.law.events, Ages fast₀ (direct i)
  turn1 : Turn grid first t₁
  turn2 : Turn grid second t₂
  turn3 : Turn grid third t₃

variable {S : Finset ℕ} {pay v : ℕ → ℝ}

def FiniteFlow.physical (a : FiniteFlow S pay v) : Physical S pay v :=
  ⟨a.low,a.origins,a.vmin,a.payEq,a.grid.law,a.steps,
    a.mean,a.raw,a.records,a.opening,a.early,a.direct,a.t₁,a.t₂,a.t₃,
    a.boundary.signed,a.debit,fun j => (a.lost j).done (r₀:=a.records),a.project,
    a.earlyByH,a.short0,a.shortAge,a.fast0,
    a.turn1.done first_ok,a.turn2.done second_ok,a.turn3.done third_ok⟩

theorem FiniteFlow.valid (a : FiniteFlow S pay v) : Construction S pay v :=
  a.physical.valid

theorem FiniteFlow.crossings (a : FiniteFlow S pay v) : Crossings S pay v :=
  physical_crossings a.physical

#print axioms FiniteFlow.valid
#print axioms FiniteFlow.crossings

end Ray

end
end CollatzLocal.Narrow.DensityRoute.Port.Source
end
