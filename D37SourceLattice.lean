module
public import D37SourceRay
public import D37Profile
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic realization of the finite threshold comparisons. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Ray
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def root : ℕ → ℕ
  | 0 => 0
  | j+1 => 4*root j+1

theorem root_exact (j : ℕ) : 3*root j+1 = 4^j := by
  induction j with
  | zero => simp [root]
  | succ n ih =>
    rw [root,pow_succ,← ih]
    ring

theorem root_gate (j : ℕ) : 2^j ∣ 3*root j+1 := by
  rw [root_exact]
  refine ⟨2^j,?_⟩
  rw [← mul_pow]
  norm_num

theorem congr_gate (j y : ℕ) :
    2^j ∣ 3*y+1 ↔ y ≡ root j [MOD 2^j] := by
  have h₁ := (root_gate j).modEq_zero_nat
  constructor
  · intro hy
    have he := Nat.ModEq.add_right_cancel' 1 (hy.modEq_zero_nat.trans h₁.symm)
    exact Nat.ModEq.cancel_left_of_coprime
      (show (2^j).Coprime 3 from (by decide : Nat.Coprime 2 3).pow_left _) he
  · intro hy
    exact Nat.modEq_zero_iff_dvd.mp (((hy.mul_left 3).add_right 1).trans h₁)

def D (b j : ℕ) : ℕ := 2^j*3^b

theorem D_pos (b j : ℕ) : 0 < D b j := by unfold D;positivity

theorem D_step (b j : ℕ) : 2*D b j = 2^(j+1)*3^b := by
  rw [D,pow_succ]
  ring

theorem match_iff {b j x y : ℕ} (hy : 2^(j+1) ∣ 3*y+1) :
    (2^(j+1) ∣ 3*x+1 ∧ x ≡ y [MOD 3^b]) ↔ x ≡ y [MOD 2*D b j] := by
  have h := ((by decide : Nat.Coprime 2 3).pow_left (j+1)).pow_right b
  rw [D_step,← Nat.modEq_and_modEq_iff_modEq_mul h,congr_gate]
  constructor
  · exact fun hu => ⟨hu.1.trans ((congr_gate _ _).mp hy).symm,hu.2⟩
  · exact fun hu => ⟨hu.1.trans ((congr_gate _ _).mp hy),hu.2⟩

structure Start (b j a : ℕ) where
  y : ℕ
  lo : D b j ≤ y
  hi : y < 3*D b j
  gate : 2^(j+1) ∣ 3*y+1
  residue : y ≡ a [MOD 3^b]

def findStart (b j a : ℕ) : Start b j a := by
  have h := ((by decide : Nat.Coprime 2 3).pow_left (j+1)).pow_right b
  let z := Nat.chineseRemainder h (root (j+1)) a
  have hz : z.val < 2*D b j := by
    rw [D_step]
    exact Nat.chineseRemainder_lt_mul _ _ _ (by positivity) (by positivity)
  let y := if z.val < D b j then z.val+2*D b j else z.val
  have hd := D_pos b j
  have h₁ : D b j ≤ y := by unfold y;split <;> omega
  have h₂ : y < 3*D b j := by unfold y;split <;> omega
  have h₃ : y ≡ z.val [MOD 2*D b j] := by
    unfold y
    split
    · exact Nat.add_modEq_left_iff.mpr dvd_rfl
    · exact Nat.ModEq.refl _
  obtain ⟨hy,ha⟩ := (match_iff (b:=b)
    ((congr_gate _ _).mpr z.property.1)).mpr h₃
  exact ⟨y,h₁,h₂,hy,ha.trans z.property.2⟩

variable {b j a : ℕ}

def Start.value (u : Start b j a) (i : ℕ) : ℕ := u.y + 2*D b j*i

theorem Start.accepts (u : Start b j a) (i : ℕ) :
    2^(j+1) ∣ 3*u.value i + 1 ∧ u.value i ≡ a [MOD 3^b] := by
  have h : u.value i ≡ u.y [MOD 2*D b j] :=
    Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  obtain ⟨h₁,h₂⟩ := (match_iff (b:=b) u.gate).mpr h
  exact ⟨h₁,h₂.trans u.residue⟩

theorem Start.position (u : Start b j a) {x : ℕ} (hd : D b j ≤ x)
    (hg : 2^(j+1) ∣ 3*x+1) (hr : x ≡ a [MOD 3^b]) :
    ∃ i, x = u.value i := by
  have hc := (match_iff (b:=b) u.gate).mp ⟨hg,hr.trans u.residue.symm⟩
  have h : u.y ≤ x := by
    by_contra! hu
    have h' := hc.add_le_of_lt hu
    have hh := u.hi
    omega
  exact (Nat.modEq_iff_exists_eq_add h).mp hc.symm

theorem Start.window (u : Start b j a) {x k : ℕ} (hk : k=2 ∨ k=3)
    (hd : D b j ≤ x) (hx : x < 3*k*D b j)
    (hg : 2^(j+1) ∣ 3*x+1) (hr : x ≡ a [MOD 3^b]) :
    ∃ i ≤ k, x = u.value i := by
  obtain ⟨i,rfl⟩ := u.position hd hg hr
  refine ⟨i,?_,rfl⟩
  by_contra! hu
  have h := Nat.mul_le_mul_left (2*D b j) (show k+1 ≤ i from hu)
  have h' := u.lo
  unfold value at hx
  rcases hk with rfl|rfl <;> omega

theorem Start.inj (u : Start b j a) : Function.Injective u.value := by
  intro i l h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) (D_pos _ _)) (Nat.add_left_cancel h)

def Start.first (u : Start b j a) : ℝ := (u.y:ℝ)/D b j

theorem Start.bounds (u : Start b j a) : 1 ≤ u.first ∧ u.first < 3 := by
  have h : (0:ℝ)<D b j := by exact_mod_cast D_pos b j
  rw [first,le_div_iff₀ h,div_lt_iff₀ h,one_mul]
  exact ⟨by exact_mod_cast u.lo,by exact_mod_cast u.hi⟩

theorem Start.scale (u : Start b j a) (i : ℕ) :
    (u.value i:ℝ) = D b j*(u.first+2*i) := by
  have h : (0:ℝ)<D b j := by exact_mod_cast D_pos b j
  unfold value first
  push_cast
  rw [mul_add,mul_div_cancel₀ _ h.ne']
  ring

/-- For any fixed finite collection of indices, take the union of these
finite sets before constructing the common grid. -/
def Start.knots (u : Start b j a) (k : ℕ) : Finset ℝ :=
  insert u.first (((range (k+1)).image (fun i : ℕ => (u.first+2*i)/(k:ℝ))).filter
    (fun t => 1 ≤ t ∧ t ≤ 3))

theorem Start.knots_valid (u : Start b j a) (k : ℕ) :
    ∀ t ∈ u.knots k, 1 ≤ t ∧ t ≤ 3 := by
  intro t ht
  rcases mem_insert.mp ht with rfl|ht
  · exact ⟨u.bounds.1,u.bounds.2.le⟩
  · exact (mem_filter.mp ht).2

def Start.phase (u : Start b j a) {k : ℕ} {T : Finset ℝ} (h : u.knots k ⊆ T) :
    Phase T k := by
  refine ⟨u.first,u.bounds.1,u.bounds.2,h (mem_insert_self _ _),?_⟩
  intro i hi hl hu
  exact h (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)),hl,hu⟩))

#print axioms findStart
#print axioms Start.window
#print axioms Start.phase

def block (c : ℝ) (d k : ℕ) (θ : ℝ) (x : ℕ) : ℝ :=
  (x:ℝ)^(c-1)*((if (d:ℝ)*θ ≤ x then 1 else 0) -
    (if (d:ℝ)*θ*k ≤ x then 1 else 0))

theorem D_weight (b j : ℕ) (c : ℝ) :
    ((3:ℝ)^c)^b/(3:ℝ)^b * e (c-1)^j = (D b j:ℝ)^(c-1) := by
  unfold D e
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),
      mul_comm (j:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_sub_one (by positivity : (3:ℝ)^b ≠ 0),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),
      mul_comm (b:ℝ),Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),mul_comm]

theorem Start.physical_layer (u : Start b j a) {k : ℕ} (hk : 0 < k)
    {T : Finset ℝ} (h : u.knots k ⊆ T) (g : Grid T) (c : ℝ) (i : ℕ) :
    ((3:ℝ)^c)^b/(3:ℝ)^b * e (c-1)^j * (u.phase h).realized g c i =
      ∑ x ∈ (range (k+1)).image u.value, block c (D b j) k (g.cut i) x := by
  have hd : 0 < (D b j:ℝ) := by exact_mod_cast D_pos b j
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [D_weight,Phase.realized,mul_sum,sum_image u.inj.injOn]
  apply sum_congr rfl
  intro t _
  have hp : 0 < u.first+2*t := by
    linarith only [u.bounds.1,Nat.cast_nonneg (α:=ℝ) t]
  have h₁ : (D b j:ℝ)*g.cut i ≤ u.value t ↔ g.cut i ≤ u.first+2*t := by
    rw [u.scale,mul_le_mul_iff_right₀ hd]
  have h₂ : (D b j:ℝ)*g.cut i*k ≤ u.value t ↔ g.cut i ≤ (u.first+2*t)/k := by
    rw [le_div_iff₀ hk',u.scale,mul_assoc,mul_le_mul_iff_right₀ hd]
  unfold block
  rw [if_congr h₁ rfl rfl,if_congr h₂ rfl rfl,u.scale,
    Real.mul_rpow hd.le hp.le,mul_assoc]
  rfl

theorem block_pos {d k x : ℕ} {θ c : ℝ} (hk : 1 ≤ k) (hθ : 0 ≤ θ) :
    0 ≤ block c d k θ x := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold block
  apply mul_nonneg (by positivity)
  apply sub_nonneg.mpr
  split
  · rename_i h
    rw [ite_eq_left ((le_mul_of_one_le_right (by positivity) hk').trans h)]
  · split <;> norm_num

theorem Start.below {x k : ℕ} (u : Start b j a) (hk : k=2 ∨ k=3)
    (hg : 2^(j+1) ∣ 3*x+1) (hr : x ≡ a [MOD 3^b])
    {θ c : ℝ} (hl : 1 ≤ θ) (hu : θ ≤ 3) (hc : block c (D b j) k θ x ≠ 0) :
    x ∈ (range (k+1)).image u.value := by
  have hp : 0 ≤ (D b j:ℝ) := by positivity
  have hk' : (1:ℝ) ≤ k := by rcases hk with rfl|rfl <;> norm_num
  have hx : D b j ≤ x := by
    have h : (D b j:ℝ)*θ ≤ x := by
      by_contra! hn
      have hh := lt_of_lt_of_le hn (le_mul_of_one_le_right
        (mul_nonneg hp (zero_le_one.trans hl)) hk')
      exact hc (by rw [block,ite_eq_right hn.not_ge,ite_eq_right hh.not_ge,sub_self,mul_zero])
    exact_mod_cast (le_mul_of_one_le_right hp hl).trans h
  have hx' : x < 3*k*D b j := by
    have h : (x:ℝ) < (D b j:ℝ)*θ*k := by
      by_contra! hn
      have hh := (le_mul_of_one_le_right
        (mul_nonneg hp (zero_le_one.trans hl)) hk').trans hn
      exact hc (by rw [block,ite_eq_left hh,ite_eq_left hn,sub_self,mul_zero])
    have h₁ := h.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu hp) (Nat.cast_nonneg k))
    rw [show (D b j:ℝ)*3*k = 3*k*D b j by ring] at h₁
    exact_mod_cast h₁
  obtain ⟨i,hi,he⟩ := u.window hk hx hx' hg hr
  exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),he.symm⟩

#print axioms Start.physical_layer
#print axioms Start.below

def cell (b j a L : ℕ) : Finset ℕ :=
  (range L).filter (fun x => 2^(j+1) ∣ 3*x+1 ∧ x ≡ a [MOD 3^b])

theorem Start.cell_eq (u : Start b j a) {k L : ℕ} (hk : k=2 ∨ k=3)
    (hL : (3+2*k)*D b j ≤ L) {T : Finset ℝ} (h : u.knots k ⊆ T)
    (g : Grid T) (c : ℝ) (i : ℕ) (hi : i ∈ g.law.events) :
    ∑ x ∈ cell b j a L, block c (D b j) k (g.cut i) x =
      ((3:ℝ)^c)^b/(3:ℝ)^b * e (c-1)^j * (u.phase h).realized g c i := by
  rw [u.physical_layer (by omega)]
  symm
  refine sum_subset ?_ ?_
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    have hl : u.value t < L := by
      have h₁ : t ≤ k := Nat.le_of_lt_succ (mem_range.mp ht)
      have h₂ := Nat.mul_le_mul_left (2*D b j) h₁
      have h₃ := u.hi
      unfold value
      nlinarith only [h₂,h₃,hL]
    exact mem_filter.mpr ⟨mem_range.mpr hl,u.accepts t⟩
  · intro x hx hn
    obtain ⟨_,hg,hr⟩ := mem_filter.mp hx
    by_contra! h'
    exact hn (u.below hk hg hr (g.support i hi).1 (g.support i hi).2 h')

theorem Start.cell_le (u : Start b j a) {k : ℕ} (hk : k=2 ∨ k=3)
    (L : ℕ) {T : Finset ℝ} (h : u.knots k ⊆ T)
    (g : Grid T) (c : ℝ) (i : ℕ) (hi : i ∈ g.law.events) :
    ∑ x ∈ cell b j a L, block c (D b j) k (g.cut i) x ≤
      ((3:ℝ)^c)^b/(3:ℝ)^b * e (c-1)^j * (u.phase h).realized g c i := by
  refine le_trans ?_ (le_of_eq (u.cell_eq hk
    (le_max_left ((3+2*k)*D b j) L) h g c i hi))
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans_le (le_max_right _ _)),h₂⟩
  · intro x _ _
    exact block_pos (by omega) (zero_le_one.trans (g.support i hi).1)

#print axioms Start.cell_eq
#print axioms Start.cell_le

def catalog (B H : ℕ) : Finset ℝ :=
  (range B).biUnion fun b => (range H).biUnion fun j =>
    (range (3^b)).biUnion fun a =>
      (findStart b j a).knots 2 ∪ (findStart b j a).knots 3

theorem catalog_valid (B H : ℕ) : ∀ t ∈ catalog B H, 1 ≤ t ∧ t ≤ 3 := by
  intro t ht
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp ht
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
  obtain ⟨a,_,ha⟩ := mem_biUnion.mp hj
  rcases mem_union.mp ha with h|h
  · exact (findStart b j a).knots_valid 2 t h
  · exact (findStart b j a).knots_valid 3 t h

/-- A single finite grid suffices for every depth, every trit class, and
all prefix tests within any given bounds. -/
theorem catalog_exists (B H : ℕ) : Nonempty (Grid (catalog B H)) :=
  grid_exists _ (catalog_valid B H)

theorem catalog_contains {B H k : ℕ} (hb : b < B) (hj : j < H) (ha : a < 3^b)
    (hk : k=2 ∨ k=3) : (findStart b j a).knots k ⊆ catalog B H := by
  intro t ht
  refine mem_biUnion.mpr ⟨b,mem_range.mpr hb,mem_biUnion.mpr
    ⟨j,mem_range.mpr hj,mem_biUnion.mpr ⟨a,mem_range.mpr ha,?_⟩⟩⟩
  rcases hk with rfl|rfl
  · exact mem_union_left _ ht
  · exact mem_union_right _ ht

variable {B H k : ℕ}

def select (hb : b < B) (hh : 0 < H) (hk : k=2 ∨ k=3) (a j : ℕ) :
    Phase (catalog B H) k :=
  (findStart b (j%H) (a%3^b)).phase
    (catalog_contains hb (Nat.mod_lt _ hh) (Nat.mod_lt _ (by positivity)) hk)

theorem samePhase {T : Finset ℝ} {u v : Phase T k} (h : u.s=v.s) : u=v := by
  cases u
  cases v
  dsimp at h
  subst_vars
  rfl

theorem select_eq (hb : b < B) (hh : 0 < H) (hk : k=2 ∨ k=3)
    (ha : a < 3^b) (hj : j < H) :
    select hb hh hk a j = (findStart b j a).phase (catalog_contains hb hj ha hk) := by
  apply samePhase
  change (findStart b (j%H) (a%3^b)).first = (findStart b j a).first
  rw [Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt ha]

def positive (b n L : ℕ) (c θ : ℝ) (a : ℕ) : ℝ :=
  ∑ j ∈ range n, ∑ x ∈ cell b j a L, block c (D b j) 2 θ x

def negative (b L : ℕ) (c θ : ℝ) (a : ℕ) : ℝ :=
  ∑ x ∈ cell b 0 a L, block c (D b 0) 3 θ x

theorem positive_eq {n L i : ℕ} (g : Grid (catalog B H)) (hi : i ∈ g.law.events)
    (hb : b < B) (hh : 0 < H) (hn : n ≤ H) (ha : a < 3^b)
    (c : ℝ) (hL : ∀ j < n, 7*D b j ≤ L) :
    positive b n L c (g.cut i) a =
      ((3:ℝ)^c)^b/(3:ℝ)^b * mass g (select hb hh (k:=2) (Or.inl rfl) a) c n i := by
  unfold positive mass
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := (mem_range.mp hj).trans_le hn
  rw [select_eq hb hh _ ha h,← mul_assoc]
  exact (findStart b j a).cell_eq (Or.inl rfl) (hL _ (mem_range.mp hj))
    (catalog_contains hb h ha (Or.inl rfl)) g c i hi

theorem positive_le {n i : ℕ} (g : Grid (catalog B H)) (hi : i ∈ g.law.events)
    (hb : b < B) (hh : 0 < H) (hn : n ≤ H) (ha : a < 3^b) (L : ℕ) (c : ℝ) :
    positive b n L c (g.cut i) a ≤
      ((3:ℝ)^c)^b/(3:ℝ)^b * mass g (select hb hh (k:=2) (Or.inl rfl) a) c n i := by
  unfold positive mass
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have h := (mem_range.mp hj).trans_le hn
  rw [select_eq hb hh _ ha h,← mul_assoc]
  exact (findStart b j a).cell_le (Or.inl rfl) L
    (catalog_contains hb h ha (Or.inl rfl)) g c i hi

theorem negative_eq {L i : ℕ} (g : Grid (catalog B H)) (hi : i ∈ g.law.events)
    (hb : b < B) (hh : 0 < H) (ha : a < 3^b) (c : ℝ) (hL : 9*D b 0 ≤ L) :
    negative b L c (g.cut i) a =
      ((3:ℝ)^c)^b/(3:ℝ)^b * (select hb hh (k:=3) (Or.inr rfl) a 0).realized g c i := by
  unfold negative
  rw [select_eq hb hh _ ha hh]
  have h := (findStart b 0 a).cell_eq (k:=3) (Or.inr rfl) hL
    (catalog_contains hb hh ha (Or.inr rfl)) g c i hi
  simpa only [pow_zero,mul_one] using h

#print axioms catalog_exists
#print axioms positive_le
#print axioms negative_eq

open CollatzPosDens CollatzPosDens.Level.FixedTime

def valuation (x : ℕ) := padicValNat 2 (3*x+1)

theorem gated (j x : ℕ) : 2^(j+1) ∣ 3*x+1 ↔ j < valuation x :=
  Nat.pow_dvd_iff_le_padicValNat (by decide : (2:ℕ) ≠ 1) (by omega)

theorem isOdd (x : ℕ) : 0 < valuation x ↔ Odd x := by
  rw [← gated,Nat.odd_iff]
  norm_num
  omega

def pixel (b n x : ℕ) (θ : ℝ) : ℝ :=
  if (D b n:ℝ)*θ ≤ (x:ℝ) then 1 else 0

theorem calcBlock (b j x : ℕ) (c θ : ℝ) :
    block c (D b j) 2 θ x =
      (x:ℝ)^(c-1)*(pixel b j x θ - pixel b (j+1) x θ) := by
  have h : D b (j+1) = 2*D b j := (D_step b j).symm
  unfold block pixel
  rw [h,Nat.cast_mul,Nat.cast_ofNat,
    show (D b j:ℝ)*θ*2 = 2*D b j*θ by ring]

def stripAt (b n x : ℕ) (c θ : ℝ) :=
  ∑ j ∈ range n, if 2^(j+1) ∣ 3*x+1 then block c (D b j) 2 θ x else 0

theorem telescope (b n x : ℕ) (c θ : ℝ) :
    stripAt b n x c θ =
      (x:ℝ)^(c-1)*(pixel b 0 x θ - pixel b (min n (valuation x)) x θ) := by
  induction n with
  | zero => simp [stripAt]
  | succ n ih =>
    unfold stripAt at *
    rw [sum_range_succ,ih]
    simp only [gated]
    split
    · rename_i h
      rw [min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),calcBlock]
      ring
    · rename_i h
      rw [min_eq_right (le_of_not_gt h),min_eq_right
          (Nat.le_succ_of_le (le_of_not_gt h)),add_zero]

theorem collect {Q L j : ℕ} (hQ : 0 < Q) (f V : ℕ → ℝ) :
    (∑ a ∈ range Q, V a *
        ∑ x ∈ range L with 2^(j+1) ∣ 3*x+1 ∧ x ≡ a [MOD Q], f x) =
      ∑ x ∈ range L, V (x%Q) * (if 2^(j+1) ∣ 3*x+1 then f x else 0) := by
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (x%Q) (mem_range.mpr (Nat.mod_lt x hQ))]
  · simp only [(Nat.mod_modEq x Q).symm,and_true]
  · intro a ha hn
    have h : ¬ x ≡ a [MOD Q] := by
      intro he
      exact hn (by rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp ha)] at he; exact he.symm)
    simp [h]

theorem collect_pos (b n L : ℕ) (c θ : ℝ) (V : ℕ → ℝ) :
    ∑ a ∈ range (3^b), V a * positive b n L c θ a =
      ∑ x ∈ range L, V (x%3^b) * stripAt b n x c θ := by
  unfold positive stripAt cell
  simp only [mul_sum]
  rw [sum_comm (s:=range (3^b)),sum_comm (s:=range L)]
  apply sum_congr rfl
  intro j _
  simp only [← mul_sum]
  exact collect (by positivity) (block c (D b j) 2 θ) V

theorem collect_neg (b L : ℕ) (c θ : ℝ) (V : ℕ → ℝ) :
    ∑ a ∈ range (3^b), V a * negative b L c θ a =
      ∑ x ∈ range L, V (x%3^b)*(if Odd x then block c (D b 0) 3 θ x else 0) := by
  unfold negative cell
  rw [collect (by positivity)]
  exact sum_congr rfl fun x _ => by simp only [gated,isOdd]

def signedAt (b x : ℕ) (θ : ℝ) : ℝ :=
  if Odd x then r x * ((if (D b 0:ℝ)*θ*3 ≤ x then 1 else 0) -
    (if (D b 0:ℝ)*θ*3 ≤ collatzAccel x then 1 else 0)) else 0

def shifted (b x : ℕ) (θ : ℝ) : Prop :=
  Odd x ∧ (x:ℝ) < (D b (valuation x):ℝ)*θ ∧ (D b (valuation x):ℝ)*θ ≤ (x:ℝ)+1/3

instance shift_decidable (b x : ℕ) (θ : ℝ) : Decidable (shifted b x θ) := by
  unfold shifted;infer_instance

theorem signed_local (b n x : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    stripAt b n x c₀ θ - (if Odd x then block c₀ (D b 0) 3 θ x else 0) ≤
      signedAt b x θ + (if shifted b x θ then r x else 0) := by
  rw [telescope]
  by_cases ho : Odd x
  · have hx : 0 < (x:ℝ) := by exact_mod_cast ho.pos
    let m := min n (valuation x)
    have hp : (D b m:ℝ)*θ ≤ (D b (valuation x):ℝ)*θ := by
      apply mul_le_mul_of_nonneg_right _ hθ
      exact_mod_cast Nat.mul_le_mul_right (3^b)
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (min_le_right n (valuation x)))
    have hc : (collatzAccel x:ℝ)*(2:ℝ)^(valuation x) = 3*x+1 := by
      rw [mul_comm]
      exact_mod_cast two_pow_mul_collatzAccel x
    have hr := r_pos hx
    rw [ite_eq_left ho,signedAt,ite_eq_left ho,block,Nat.cast_ofNat]
    change r x*(pixel b 0 x θ-pixel b m x θ) -
        r x*((if (D b 0:ℝ)*θ ≤ x then 1 else 0) -
          (if (D b 0:ℝ)*θ*3 ≤ x then 1 else 0)) ≤ _
    unfold pixel
    by_cases hu : (D b 0:ℝ)*θ*3 ≤ collatzAccel x
    · have ht : (D b (valuation x):ℝ)*θ ≤ (x:ℝ)+1/3 := by
        have h := mul_le_mul_of_nonneg_right hu
          (by positivity : (0:ℝ) ≤ (2:ℝ)^(valuation x))
        rw [hc] at h
        unfold D at h ⊢
        push_cast at h ⊢
        linarith only [h]
      rw [ite_eq_left hu]
      by_cases he : (D b m:ℝ)*θ ≤ x
      · rw [ite_eq_left he]
        split_ifs <;> linarith only [hr]
      · have hy : shifted b x θ := ⟨ho,(not_le.mp he).trans_le hp,ht⟩
        rw [ite_eq_right he,ite_eq_left hy]
        linarith only [hr]
    · rw [ite_eq_right hu]
      split_ifs <;> linarith only [hr]
  · have hm : valuation x = 0 := Nat.eq_zero_of_not_pos fun h => ho ((isOdd x).mp h)
    have hs : ¬ shifted b x θ := fun h => ho h.1
    simp [hm,signedAt,ho,hs]

#print axioms telescope
#print axioms collect_pos
#print axioms signed_local

def lowSigned (L : ℕ) (V : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ x ∈ range L, V (x%3^21)*signedAt 21 x θ

def normalizedMean (b : ℕ) (V : ℕ → ℝ) : ℝ :=
  ∑ a ∈ range (3^b), V a/(3:ℝ)^b

theorem normalized_le_one {V : ℕ → ℝ} (b : ℕ) (hv : ∀ a, V a ≤ 1) :
    normalizedMean b V ≤ 1 := by
  unfold normalizedMean
  calc
    _ ≤ ∑ _ ∈ range (3^b), 1/(3:ℝ)^b := sum_le_sum fun a _ =>
      div_le_div_of_nonneg_right (hv a) (by positivity)
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div,
        div_self (by positivity)]

def defects (L : ℕ) {θ : ℝ} (ht : 1 ≤ θ) : Shift θ where
  sites := (range L).filter fun x => shifted 21 x θ
  date := fun x => valuation x-1
  positive := ht
  miss := by
    intro x hx
    obtain ⟨_,ho,hl,_⟩ := mem_filter.mp hx
    rw [Nat.sub_add_cancel (show 1 ≤ valuation x from (isOdd x).mpr ho)]
    unfold D at hl
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hl
    exact hl
  touch := by
    intro x hx
    obtain ⟨_,ho,_,hu⟩ := mem_filter.mp hx
    rw [Nat.sub_add_cancel (show 1 ≤ valuation x from (isOdd x).mpr ho)]
    unfold D at hu
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hu
    exact hu

theorem signed_sum {θ : ℝ} (ht : 1 ≤ θ) {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a)
    (hu : ∀ a, V a ≤ 1) (L n : ℕ) :
    (∑ a ∈ range (3^21), V a * (positive 21 n L c₀ θ a - negative 21 L c₀ θ a)) ≤
      lowSigned L V θ + ∑ x ∈ (defects L ht).sites, r x := by
  simp only [mul_sub,sum_sub_distrib]
  rw [collect_pos,collect_neg,← sum_sub_distrib]
  change _ ≤ (∑ x ∈ range L, V (x%3^21)*signedAt 21 x θ) +
    ∑ x ∈ range L with shifted 21 x θ, r x
  rw [sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left (signed_local 21 n x (zero_le_one.trans ht))
    (hv (x%3^21))).trans ?_
  rw [mul_add]
  apply add_le_add le_rfl
  exact mul_le_of_le_one_left (by
    split
    · unfold r;positivity
    · exact le_rfl) (hu _)

/-- The lower opening estimate for a finite list of actual odd Collatz
steps. Only the values of the trit profile on one period are used. -/
def actualBoundary (g : Grid (catalog B H)) (hb : 21 < B) (hn : 100 ≤ H)
    {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a) (hu : ∀ a, V a ≤ 1) :
    Boundary g (normalizedMean 21 V) (fun i => lowSigned (2^144) V (g.cut i)) := by
  have hh : 0 < H := by omega
  refine ⟨range (3^21),fun a => V a/(3:ℝ)^21,fun a _ =>
    div_nonneg (hv a) (by positivity),rfl,normalized_le_one _ hu,
    select hb hh (k:=2) (Or.inl rfl),fun a => select hb hh (k:=3) (Or.inr rfl) a 0,
    fun i hi => defects (2^144) (g.support _ hi).1,?_⟩
  intro i hi
  refine le_trans (le_of_eq ?_) (signed_sum (g.support i hi).1 hv hu (2^144) 100)
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro a ha
  have hL : ∀ j < 100, 7*D 21 j ≤ 2^144 := by
    intro j hj
    have h₁ := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hj.le
    exact (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_right (3^21) h₁)).trans (by decide)
  rw [positive_eq g hi hb hh hn (mem_range.mp ha) c₀ hL,
    negative_eq g hi hb hh (mem_range.mp ha) c₀ (by decide)]
  unfold gridScale
  ring

theorem actual_opening (g : Grid (catalog B H)) (hb : 21 < B) (hn : 100 ≤ H)
    {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a) (hu : ∀ a, V a ≤ 1) :
    initialSignal (normalizedMean 21 V) g.law.moment ≤
      g.law.avg (fun i => lowSigned (2^144) V (g.cut i)) :=
  (actualBoundary g hb hn hv hu).signed

#print axioms actual_opening

/-- The elementary dyadic strip for any finite cutoff. No assumption on
the integer set or on the digits of visited sites is needed here. -/
def actualCover (g : Grid (catalog B H)) (hb : b < B) (hh : 0 < H)
    {n : ℕ} (hn : n ≤ H) {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a) (L : ℕ) (c : ℝ) :
    Cover g (normalizedMean b V) c (((3:ℝ)^c)^b)
      (fun i => ∑ x ∈ range L, V (x%3^b)*stripAt b n x c (g.cut i)) := by
  refine ⟨range (3^b),fun a => V a/(3:ℝ)^b,
    fun a _ => div_nonneg (hv a) (by positivity),rfl,
    select hb hh (k:=2) (Or.inl rfl),n,by positivity,?_⟩
  intro i hi
  rw [← collect_pos,mul_sum]
  apply sum_le_sum
  intro a ha
  refine (mul_le_mul_of_nonneg_left
    (positive_le g hi hb hh hn (mem_range.mp ha) L c) (hv a)).trans_eq ?_
  ring

theorem physical_primary (g : Grid (catalog B H)) (hb : b < B) (hh : 0 < H)
    {n : ℕ} (hn : n ≤ H) {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a) (L : ℕ) :
    g.law.avg (fun i => ∑ x ∈ range L, V (x%3^b)*stripAt b n x c₀ (g.cut i)) ≤
      ((3:ℝ)^c₀)^b * (normalizedMean b V * (G 1*(d c₀-1))) := by
  apply (actualCover g hb hh hn hv L c₀).bound
  intro a
  rw [mass₀,← geo]
  exact geo_upper _

theorem physical_later (g : Grid (catalog B H)) (hb : b < B) (hh : 0 < H)
    {n : ℕ} (hn : n ≤ H) {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a) (L : ℕ)
    {c : ℝ} (hl : c₀ ≤ c) (hu : c ≤ 0.072) :
    g.law.avg (fun i => ∑ x ∈ range L, V (x%3^b)*stripAt b n x c (g.cut i)) ≤
      ((3:ℝ)^c)^b * (normalizedMean b V * (9*(d c-1)/(2*c))) :=
  (actualCover g hb hh hn hv L c).later hl hu

#print axioms physical_primary
#print axioms physical_later

def reserve (μ θ : ℝ) : ℝ :=
  μ*θ*((3:ℝ)^c₀)^21*e (201*κ₀)*((d c₀-1)/17)/(2*c₀)

theorem low_margin (g : Grid (catalog B H)) (hb : 21 < B) (hn : 100 ≤ H)
    {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a) (hu : ∀ a, V a ≤ 1)
    (htotal : 6016/10^7 ≤ normalizedMean 21 V) :
    214000000/10^12 + reserve (normalizedMean 21 V) g.law.moment ≤
      g.law.avg (fun i => lowSigned (2^144) V (g.cut i)) := by
  refine le_trans ?_ (actual_opening g hb hn hv hu)
  rw [← le_sub_iff_add_le]
  refine (opening_lower _ _ htotal g.law.lower).trans_eq ?_
  unfold reserve initialSignal
  ring

theorem reserve_pays {μ : ℝ} (R : Records lateSlope μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    initialCharge θ R ≤ reserve μ θ := by
  have h : (∑ j ∈ range 8980, e (activeLoss (j+1:ℕ))*R.delta j) ≤
      e (201*κ₀) * (μ/17) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left R.bound (e_pos _).le)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← mul_assoc,← e_add]
    refine mul_le_mul_of_nonneg_right (e_mono ?_) (R.nonnegative _ (mem_range.mp hj))
    unfold activeLoss
    linarith only [mul_le_mul_of_nonneg_right late_rate
      (by positivity : (0:ℝ) ≤ ↑(j+1:ℕ))]
  have hp : 0 < c₀ := by norm_num [c₀]
  have hd : 0 ≤ d c₀-1 := by linarith only [d₀_bounds.1]
  refine (mul_le_mul_of_nonneg_left h
    (show 0 ≤ θ * ((3:ℝ)^c₀)^21 * ((d c₀-1)/(2*c₀)) by positivity)).trans_eq ?_
  unfold reserve
  ring

variable {U : ℕ → ℕ}

def primaryValue (U : ℕ → ℕ) := Profile.profile Profile.primary (19/20) U

theorem primary_raw (h : Profile.Checked Profile.primary U)
    (ht : Profile.HasTotal Profile.primary U) :
    (4727783172326704:ℝ)*(1+e c₀/2) ≤
      normalizedMean 21 (primaryValue U)*3^21*1140162560 := by
  rw [normalizedMean,← sum_div,div_mul_cancel₀ _ (by positivity)]
  exact Profile.total_primary h ht

/-- One finite positive expectation of the signed boundary of actual
odd integers, with the full Bellman reserve already set aside. Only
the integer row and total tests for the primary profile are inputs. -/
theorem supplied_low (h : Profile.Checked Profile.primary U)
    (ht : Profile.HasTotal Profile.primary U) :
    ∃ g : Grid (catalog 9002 14234),
      214000000/10^12 + reserve (normalizedMean 21 (primaryValue U)) g.law.moment ≤
        g.law.avg (fun i => lowSigned (2^144) (primaryValue U) (g.cut i)) := by
  obtain ⟨g⟩ := catalog_exists 9002 14234
  exact ⟨g,low_margin g (by decide) (by decide) (Profile.gate h).nonneg
    (Profile.gate h).upper (scaled_mean (primary_raw h ht))⟩

def profileLift (c : Profile.Config) (s α : ℝ) (U : ℕ → ℕ) (x j : ℕ) :=
  e α * Profile.profile c s U x /
    Profile.transfer s (Profile.profile c s U) (x+3*c.n*j)

def profileRelease {c : Profile.Config} {s α : ℝ}
    (h : Profile.Checked c U) (rate : Profile.Rate c s α)
    {before after : ℝ} (I : Finset ℕ)
    (coeff site carry date : ℕ → ℕ)
    (w : ℕ → ℝ) (hw : ∀ x ∈ I, 0 ≤ w (coeff x))
    (hu : ∀ x ∈ I, site x%3 ≠ 0)
    (prior : before = ∑ x ∈ I, w (coeff x))
    (next : after = ∑ x ∈ I, w (coeff x) * (∑ j ∈ range 3,
      profileLift c s α U (site x) ((carry x + 2^(date x)*j)%3)^16) / 3) :
    Release before after :=
  tritRelease I (fun x => w (coeff x)) (fun x => profileLift c s α U (site x))
    carry date hw (fun x hx => Profile.moment rate h (hu x hx)) prior next

#print axioms low_margin
#print axioms reserve_pays
#print axioms supplied_low
#print axioms profileRelease

theorem strip_nn {θ c : ℝ} (b n x : ℕ) (hθ : 0 ≤ θ) :
    0 ≤ stripAt b n x c θ := by
  apply sum_nonneg
  intro j _
  split
  · exact block_pos (by decide) hθ
  · exact le_rfl

/-- The two simultaneous threshold tests at an actual trit loss. -/
def Incident (b x : ℕ) (θ : ℝ) : Prop :=
  (D b 0:ℝ)*θ ≤ x ∧ (collatzAccel x:ℝ) < (D b 0:ℝ)*θ*3

theorem charge_strip {n y : ℕ} {θ : ℝ} (hy : y < 2^n)
    (hθ : 1 ≤ θ) (h : Incident b y θ) (c : ℝ) :
    stripAt b n y c θ = (y:ℝ)^(c-1) := by
  have h₁ : (y:ℝ) < (D b n:ℝ)*θ := by
    have hd : 2^n ≤ D b n := Nat.le_mul_of_pos_right _ (by positivity)
    have hl : (y:ℝ) < D b n := by exact_mod_cast hy.trans_le hd
    exact hl.trans_le (le_mul_of_one_le_right (by positivity) hθ)
  have h₂ : (y:ℝ) < (D b (valuation y):ℝ)*θ := by
    have he : (2:ℝ)^(valuation y)*collatzAccel y = 3*y+1 := by
      exact_mod_cast two_pow_mul_collatzAccel y
    have ht := mul_lt_mul_of_pos_left h.2 (by positivity : 0 < (2:ℝ)^(valuation y))
    rw [he] at ht
    unfold D at ht ⊢
    push_cast at ht ⊢
    linarith only [ht]
  have h₃ : (y:ℝ) < (D b (min n (valuation y)):ℝ)*θ := by
    rcases le_total n (valuation y) with hn|hn
    · rw [min_eq_left hn];exact h₁
    · rw [min_eq_right hn];exact h₂
  rw [telescope,pixel,pixel,ite_eq_left h.1,ite_eq_right h₃.not_ge,sub_zero,mul_one]

/-- Comparison against all sites in the dyadic shell, without assuming
that the chosen sites are uniform among any trit classes. -/
theorem capture {n : ℕ} {θ : ℝ} {V : ℕ → ℝ} (hv : ∀ a, 0 ≤ V a) (c : ℝ)
    (hθ : 1 ≤ θ) (S : Finset ℕ)
    (good : ∀ x ∈ S, x < 2^n ∧ Incident b x θ) :
    (∑ x ∈ S, V (x%3^b)*(x:ℝ)^(c-1)) ≤
      ∑ x ∈ range (2^n), V (x%3^b)*stripAt b n x c θ := by
  calc
    _ = ∑ x ∈ S, V (x%3^b)*stripAt b n x c θ := by
      refine sum_congr rfl ?_
      intro x hx
      rw [charge_strip (good x hx).1 hθ (good x hx).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_range.mpr (good x hx).1)
      (fun x _ _ => mul_nonneg (hv _) (strip_nn _ _ _ (zero_le_one.trans hθ)))

/-- The empirical horizon weights are nonnegative and have the stated
full-grid mean. The charged sites are unique and lie at the actual cut.
The factor λ is independent of the threshold choice and the physical site. -/
structure Observed (g : Grid (catalog B H)) (b n : ℕ) (μ c scale : ℝ)
    (debit : ℕ → ℝ) where
  V : ℕ → ℝ
  nonneg : ∀ a, 0 ≤ V a
  mean : normalizedMean b V = μ
  sites : ℕ → Finset ℕ
  good : ∀ i ∈ g.law.events, ∀ x ∈ sites i, x < 2^n ∧ Incident b x (g.cut i)
  factor : ℝ
  pos : 0 ≤ factor
  payment : ∀ i ∈ g.law.events,
    debit i ≤ factor*(∑ x ∈ sites i, V (x%3^b)*(x:ℝ)^(c-1))
  price : factor*((3:ℝ)^c)^b ≤ scale

theorem Phase.realized_nn {T : Finset ℝ} (g : Grid T) (p : Phase T 2) (c : ℝ)
    {i : ℕ} (hi : i ∈ g.law.events) : 0 ≤ p.realized g c i := by
  apply sum_nonneg
  intro j _
  have hs : 0 ≤ p.s+2*j := by linarith only [p.lo,Nat.cast_nonneg (α:=ℝ) j]
  refine mul_nonneg (Real.rpow_nonneg hs _) (sub_nonneg.mpr ?_)
  have hθ := (g.support i hi).1
  by_cases h : g.cut i ≤ (p.s+2*j)/((2:ℕ):ℝ)
  · rw [ite_eq_left h,ite_eq_left (show g.cut i ≤ p.s+2*j by
      norm_num at h;linarith only [h,hθ])]
  · rw [ite_eq_right h]
    split <;> norm_num

def Observed.toCover {n : ℕ} {μ c scale : ℝ} {debit : ℕ → ℝ}
    {g : Grid (catalog B H)} (a : Observed g b n μ c scale debit)
    (hb : b < B) (hh : 0 < H) (hn : n ≤ H) :
    Cover g μ c scale debit := by
  let p := select hb hh (k:=2) (Or.inl rfl)
  have hp := a.pos
  have hprice := a.price
  have hscale : 0 ≤ scale := (mul_nonneg hp (by positivity)).trans hprice
  refine ⟨range (3^b),fun x => a.V x/(3:ℝ)^b,
    fun x _ => div_nonneg (a.nonneg x) (by positivity),a.mean,p,n,hscale,?_⟩
  intro i hi
  have h₀ := capture a.nonneg c (g.support _ hi).1 (a.sites i) (a.good i hi)
  have h₁ := (actualCover g hb hh hn a.nonneg (2^n) c).incident i hi
  let M := ∑ x ∈ range (3^b), a.V x/(3:ℝ)^b * mass g (p x) c n i
  have hM : 0 ≤ M := by
    refine sum_nonneg ?_
    intro x _
    refine mul_nonneg (div_nonneg (a.nonneg x) (by positivity)) (sum_nonneg ?_)
    intro j _
    exact mul_nonneg (pow_nonneg (e_pos _).le _) ((p x j).realized_nn g c hi)
  refine (a.payment i hi).trans ((mul_le_mul_of_nonneg_left (h₀.trans h₁) hp).trans ?_)
  change a.factor * (((3:ℝ)^c)^b*M) ≤ scale*M
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprice hM

#print axioms charge_strip
#print axioms capture
#print axioms Observed.toCover

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Ray
end
