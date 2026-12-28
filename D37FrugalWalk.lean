module
public import D37FrugalColumn

/-! The packed walk computes the full discounted sum simultaneously on
each residue in a progression. At a test, one pass supplies three lifts. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000
set_option exponentiation.threshold 4000000

variable {c : Config} {T W : ℕ → ℕ} {s x t : ℕ}

theorem lower_jump (h : Suitable c) (x k : Nat) :
    readLower c T (x+k*c.n) = readLower c T x := by
  have hm : (x+k*c.n)%3=x%3 := by simp [Nat.add_mod, Nat.mul_mod, h.ternary]
  unfold readLower
  rw [hm, raw_shift, show 4*(x+k*c.n)+1=4*x+1+(4*k)*c.n by
      rw [Nat.mul_add, Nat.mul_assoc]; omega, raw_shift]

theorem numerator_jump (h : Suitable c) (x k : Nat) :
    numerator c T (x+3*(k*c.n)) = numerator c T x := by
  unfold numerator
  rw [show (x+3*(k*c.n))%3=x%3 by omega,
      show (x+3*(k*c.n))/3=x/3+k*c.n by omega,
      show 4*(x/3+k*c.n)+1=4*(x/3)+1+(4*k)*c.n by
        rw [Nat.mul_add, Nat.mul_assoc]; omega,
      show 2*(x/3+k*c.n)+1=2*(x/3)+1+(2*k)*c.n by
        rw [Nat.mul_add, Nat.mul_assoc]; omega,lower_jump h,lower_jump h]

theorem den_jump (h : Suitable c) (m x k : Nat) :
    den c T m (x+3*(k*c.n)) = den c T m x := by
  induction m generalizing x k with
  | zero => rfl
  | succ m ih =>
    rw [den, den, numerator_jump h,
        show 4*(x+3*(k*c.n))+1=4*x+1+3*((4*k)*c.n) by
          rw [Nat.mul_assoc 4 k]; omega, ih]


namespace Pages
variable (p : Pages c s W)

def line (s x j : ℕ) := x + 3*s*j

theorem line_mod (s x j : ℕ) : line s x j%3 = x%3 := by
  rw [line,mul_assoc,Nat.add_mul_mod_self_left]

include p

theorem carry (t x j : ℕ) :
    den c (expand s W) t (line s (jump s x) ((4*j+(4*x+1)/(3*s))%N)) =
    den c (expand s W) t (4*line s x j+1) := by
  let v := 4*j+(4*x+1)/(3*s)
  let z := line s (jump s x) (v%N)
  have he : 4*line s x j+1 = z + 3*((v/N)*c.n) := by
    rw [p.stride]
    calc
      _ = (4*x+1)%(3*s) + 3*s*(4*j+(4*x+1)/(3*s)) := by
        have h := Nat.mod_add_div (4*x+1) (3*s)
        unfold line
        rw [mul_add (3*s), add_left_comm _ (3*s*(4*j)), h]
        ring
      _ = (4*x+1)%(3*s) + 3*s*(v%N+N*(v/N)) := by rw [Nat.mod_add_div]
      _ = _ := by unfold z line jump;ring
  rw [he,den_jump p.suit]

theorem advance (t x : ℕ) :
    next c s W x (vec N (fun j => den c (expand s W) t (line s (jump s x) j))) =
      vec N (fun j => den c (expand s W) (t+1) (line s x j)) := by
  have hf : Fits N (fun j => den c (expand s W) t (line s (jump s x) j)) :=
    fun _ _ => (den_cap p.suit p.all _ _).trans (by decide)
  rw [next,p.num_vec,pull_vec hf (by decide) (by decide),vec_mul,vec_sum]
  have hp (j : ℕ) (_ : j<N) :
      numerator c (expand s W) (x+3*s*j) + c.a * den c (expand s W) t
        (line s (jump s x) ((4*j+(4*x+1)/(3*s))%N)) < 2^62 := by
    exact (Nat.add_le_add (numerator_cap p.suit p.all _)
      (Nat.mul_le_mul p.suit.a (den_cap p.suit p.all t _).le)).trans_lt (by decide)
  rw [shrink_vec hp]
  exact vec_congr fun j _ => by rw [p.carry]; rfl

theorem pre_eq (t x : ℕ) :
    pre c s W t x = vec N (fun j => den c (expand s W) t (line s x j)) := by
  induction t generalizing x with
  | zero => simp only [pre,den,vec_zero]
  | succ t ih => rw [pre,ih,p.advance]

theorem test_eq (x t : ℕ)
    (h : rowTest c s W x (vec N (fun j => den c (expand s W) (20+t) (line s x j))) = true)
    (hu : x%3 ≠ 0) :
    ∀ j<K, row c (expand s W) (line s x j) = true := by
  let D := fun j => den c (expand s W) (20+t) (line s x j)
  let d := fun j => D j - 1
  let u := fun j => raw c (expand s W) (x+s*(3*j))
  have hv (j : ℕ) : (line s x j)%3 ≠ 0 := by rw [line_mod]; exact hu
  have he (j : ℕ) : u j = raw c (expand s W) (line s x j) := by
    rw [show line s x j=x+s*(3*j) by unfold line; ring]
  have hf : Fits N u := fun j _ => by
    rw [he]
    exact ((raw_bound p.suit p.all (hv j)).2.trans p.suit.cap).trans_lt (by decide)
  have hd (j : ℕ) : D j < 2^34 := den_cap p.suit p.all _ _
  have h₀ (j : ℕ) (_ : j<N) : D j < high := (hd j).trans (by decide)
  simp only [rowTest,Bool.or_eq_true,beq_iff_eq,hu,false_or,Bool.and_eq_true] at h
  have hp := h.1
  rw [ones] at hp
  have hl := leAll_spec (f:=fun _ => 1) (fun _ _ => by decide) h₀ hp
  have h₁ : Fits N d := fun j _ => ((Nat.sub_le ..).trans_lt (hd j)).trans (by decide)
  have ht := h.2
  rw [p.raw_vec hu (by decide) (by decide),band_vec hf (by decide),vec_mul,
    ones,vec_diff hl,band_vec h₁ (by decide),band_vec h₁ (by decide),band_vec h₁ (by decide)] at ht
  let v := fun j => c.L*u (0*K+j)
  have hf' (j : ℕ) : 1 ≤ v j ∧ v j < high := by
    unfold v
    rw [he]
    exact bounded_price p.suit p.all (hv _)
  have h₂ (a : ℕ) (j : ℕ) (_ : j<K) : d (a*K+j) < 2^34 :=
    (Nat.sub_le ..).trans_lt (hd _)
  intro j hj
  have h₃ := judge_eq (fun j _ => (hf' j).1) (fun j _ => (hf' j).2)
    (h₂ 0) (h₂ 1) (h₂ 2) p.suit.peak ht j hj
  have hj' (a : ℕ) : d (a*K+j) ≤ den c (expand s W) 20 (line s x j+a*c.n) := by
    have h' : line s x j+a*c.n = line s x (a*K+j) := by
      rw [p.stride]
      unfold N line K
      ring
    rw [h']
    exact reduced_le p.suit p.all _ _
  simp only [v,zero_mul,zero_add,he] at h₃
  have h₄ := hj' 0
  have h₅ := hj' 1
  simp only [zero_mul,zero_add,add_zero] at h₄
  rw [one_mul c.n] at h₅
  exact row_ok p.suit p.all (hv j) h₄ h₅ (hj' 2) h₃

theorem walk (t x : ℕ) :
    (sweep c s W t x).1 =
      vec N (fun j => den c (expand s W) (19+t) (line s x j)) := by
  induction t generalizing x with
  | zero => rw [sweep];exact p.pre_eq _ _
  | succ t ih =>
    rw [sweep]
    dsimp only
    rw [ih,p.advance,Nat.add_assoc 19 t 1]

theorem covers (t x : ℕ) (h : (sweep c s W t x).2 = true) :
    ∀ i<t, ∀ j<K, let y := (jump s)^[i] x
    y%3 ≠ 0 → row c (expand s W) (line s y j) = true := by
  induction t generalizing x with
  | zero => intro i hi;omega
  | succ t ih =>
    rw [sweep] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    intro i hi j hj
    cases i with
    | zero =>
      have h₀ := h.2
      rw [p.walk,p.advance,show 19+t+1=20+t by omega] at h₀
      exact fun h' => p.test_eq x t h₀ h' j hj
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih (jump s x) h.1 i (by omega) j hj

#print axioms advance
#print axioms test_eq
#print axioms covers
end Pages
end CollatzLocal.Frugal
end
