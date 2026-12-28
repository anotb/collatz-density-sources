module
public import D37FrugalJudge
public import D37ProfilePeriodic

/-! A long sweep may replace all 20-step recursions. From any initial
tail below 2^34, one subtraction at the tested position suffices. -/
@[expose] public section
namespace CollatzLocal.Frugal
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
set_option exponentiation.threshold 6500

structure Suitable (c : Config) : Prop where
  pos : 0 < c.n
  ternary : c.n % 3 = 0
  lower : 0 < c.vf
  larger : 0 < c.vmax
  cap : c.vmax ≤ 2^32
  low : 0 < c.L
  price : c.L ≤ 2^29
  a : c.a ≤ 73132026
  b : c.b ≤ 2^29
  g : c.g ≤ 2^29
  peak : c.peak ≤ 3*R

theorem fit_primary : Suitable primary := by constructor <;> decide +kernel
theorem fit_second : Suitable second := by constructor <;> decide +kernel
theorem fit_third : Suitable third := by constructor <;> decide +kernel

def Bounded (c : Config) (T : ℕ → ℕ) : Prop :=
  ∀ z < c.n, z%3 ≠ 0 → c.vf ≤ T z ∧ T z ≤ c.vmax

def influence : ℕ → ℕ
  | 0 => 2^34-1
  | n+1 => (73132026 * influence n + R-1)/R

theorem tail_error : influence 20 = 1 := by decide +kernel

variable {c : Config} {T : ℕ → ℕ} {x m : ℕ}

theorem raw_bound (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0) :
    c.vf ≤ raw c T x ∧ raw c T x ≤ c.vmax := by
  exact hb _ (Nat.mod_lt _ hs.pos) (by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hs.ternary)]
    exact hu)

theorem read_cap (hs : Suitable c) (hb : Bounded c T) (x : ℕ) :
    readLower c T x ≤ 2^32 := by
  rw [readLower]
  split
  next h =>
    have hx : (4*x+1)%3 ≠ 0 := by omega
    have hm := Nat.mul_le_mul hs.a ((raw_bound hs hb hx).2.trans hs.cap)
    exact (Nat.div_le_div_right hm).trans (by decide +kernel)
  next h => exact (raw_bound hs hb h).2.trans hs.cap

theorem numerator_cap (hs : Suitable c) (hb : Bounded c T) (x : ℕ) :
    numerator c T x ≤ 2^61 := by
  rw [numerator]
  split
  · exact (Nat.mul_le_mul hs.g (read_cap hs hb _)).trans_eq (by decide)
  split
  · exact (Nat.mul_le_mul hs.b (read_cap hs hb _)).trans_eq (by decide)
  exact Nat.zero_le _

theorem den_cap (hs : Suitable c) (hb : Bounded c T) (m x : ℕ) :
    den c T m x < 2^34 := by
  induction m generalizing x with
  | zero => rw [den]; decide
  | succ m ih =>
    rw [den]
    have ht := Nat.mul_le_mul hs.a (ih (4*x+1)).le
    have hh := Nat.add_le_add (numerator_cap hs hb x) ht
    exact (Nat.div_le_div_right hh).trans_lt (by decide +kernel)

theorem bounded_price (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0) :
    1 ≤ c.L * raw c T x ∧ c.L * raw c T x < Batch.high := by
  have hv := raw_bound hs hb hu
  exact ⟨Nat.mul_pos hs.low (hs.lower.trans_le hv.1),
    (Nat.mul_le_mul hs.price (hv.2.trans hs.cap)).trans_lt (by decide)⟩

theorem influence_bound (hs : Suitable c) (hb : Bounded c T) (n m x : ℕ) :
    den c T (n+m) x ≤ den c T n x + influence n := by
  induction n generalizing x with
  | zero =>
    rw [zero_add,den,zero_add,influence]
    exact Nat.le_sub_one_of_lt (den_cap hs hb _ _)
  | succ n ih =>
    rw [Nat.succ_add,den,den]
    let y := 4*x+1
    have hh := Nat.mul_le_mul_left c.a (ih y)
    rw [Nat.mul_add] at hh
    have hm := Nat.mul_le_mul_right (influence n) hs.a
    have ht : c.a * den c T (n+m) y ≤ c.a * den c T n y + 73132026*influence n :=
      hh.trans (Nat.add_le_add_left hm _)
    have h' := Nat.add_le_add_left ht (numerator c T x)
    rw [← Nat.add_assoc] at h'
    refine (Nat.div_le_div_right h').trans ?_
    unfold y
    rw [influence]
    unfold R
    omega

def reduced (c : Config) (T : ℕ → ℕ) (m x : ℕ) := den c T (20+m) x - 1

theorem reduced_le (hs : Suitable c) (hb : Bounded c T) (m x : ℕ) :
    reduced c T m x ≤ den c T 20 x := by
  have h := influence_bound hs hb 20 m x
  rw [tail_error] at h
  unfold reduced
  omega

theorem up_mono {a b : ℕ} (h : a ≤ b) (i : ℕ) : up a i ≤ up b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [up,up,ceilDiv,ceilDiv]
    exact Nat.div_le_div_right (Nat.sub_le_sub_right
      (Nat.add_le_add_right (Nat.mul_le_mul ih h) _) _)

theorem cheaper (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0)
    {d : ℕ} (hd : 0 < d) (he : d ≤ den c T 20 x) :
    val c T x ≤ up (ceilDiv (c.L*raw c T x) d) 16 := by
  unfold val
  apply up_mono
  have hp := (bounded_price hs hb hu).1
  rw [← ceiling_eq hp hd,← ceiling_eq hp (hd.trans_le he)]
  exact Nat.add_le_add_left (Nat.div_le_div_left he hd) _

theorem row_ok (hs : Suitable c) (hb : Bounded c T) (hu : x%3 ≠ 0)
    {d e f : ℕ} (h₀ : d ≤ den c T 20 x) (h₁ : e ≤ den c T 20 (x+c.n))
    (h₂ : f ≤ den c T 20 (x+2*c.n))
    (h : 0 < d ∧ 0 < e ∧ 0 < f ∧ up (ceilDiv (c.L * raw c T x) d) 16 +
        up (ceilDiv (c.L * raw c T x) e) 16 + up (ceilDiv (c.L * raw c T x) f) 16 ≤ c.peak) :
    row c T x = true := by
  have e1 : raw c T (x+c.n) = raw c T x := by simp [raw]
  have e2 : raw c T (x+2*c.n) = raw c T x := raw_shift _ _ _ _
  have h1 : (x+c.n)%3 ≠ 0 := by have := hs.ternary;omega
  have h2 : (x+2*c.n)%3 ≠ 0 := by have := hs.ternary;omega
  obtain ⟨hd,he,hf,hp⟩ := h
  have ha := cheaper hs hb hu hd h₀
  have hb' := cheaper hs hb h1 he h₁
  have hc := cheaper hs hb h2 hf h₂
  rw [e1] at hb'
  rw [e2] at hc
  simp only [row,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hd.trans_le h₀,he.trans_le h₁⟩,hf.trans_le h₂⟩,
    (Nat.add_le_add (Nat.add_le_add ha hb') hc).trans hp⟩

#print axioms tail_error
#print axioms reduced_le
#print axioms row_ok
end CollatzLocal.Frugal
end
