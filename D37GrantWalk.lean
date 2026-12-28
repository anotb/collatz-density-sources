module
public import D37GrantRule
public import D37GrantJudge
public import D37FrugalComplete

/-! Each step checks the price simultaneously on 2187 addresses. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Pages (line line_mod)
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

variable {n : ℕ} {v W : ℕ → ℕ}

theorem limit33 (hf : Fits n v) (hc : caps n 33 (vec n v) = true) :
    ∀ j<n, v j < 2^33 := by
  have e : vec n v &&& ((2^33-1)*repeatOnes n) = vec n v := beq_iff_eq.mp hc
  rw [copies] at e
  intro j hj
  have h := congrArg (fun x => digit x j) e
  rw [digit_mask,digit_vec hf hj,digit_vec (const_fits (by decide : 2^33-1 < base)) hj] at h
  have h' : v j &&& (2^33-1) ≤ 2^33-1 := Nat.and_le_right
  rw [h] at h'
  exact h'.trans_lt (by decide)


theorem suitable : Suitable rule := by constructor <;> decide +kernel
variable (p : Pages rule stride W)
include p

theorem test_eq (x t : ℕ)
    (h : rowCheck W x (vec N (fun j => den rule (expand stride W) (20+t) (line stride x j))) = true)
    (hu : x%3 ≠ 0) :
    ∀ j<K, row rule (expand stride W) (line stride x j) = true := by
  let D := fun j => den rule (expand stride W) (20+t) (line stride x j)
  let d := fun j => D j - 1
  let u := fun j => raw rule (expand stride W) (x+stride*(3*j))
  have hv (j : ℕ) : (line stride x j)%3 ≠ 0 := by rw [line_mod]; exact hu
  have he (j : ℕ) : u j = raw rule (expand stride W) (line stride x j) := by
    rw [show line stride x j=x+stride*(3*j) by unfold line; ring]
  have hf : Fits N u := fun j _ => by
    rw [he]
    exact ((raw_bound p.suit p.all (hv j)).2.trans p.suit.cap).trans_lt (by decide)
  have hd (j : ℕ) : D j < 2^34 := den_cap p.suit p.all _ _
  have h₀ (j : ℕ) (_ : j<N) : D j < high := (hd j).trans (by decide)
  simp only [rowCheck,Bool.or_eq_true,beq_iff_eq,hu,false_or,Bool.and_eq_true] at h
  have hp := h.1.1
  rw [ones] at hp
  have hl := leAll_spec (f:=fun _ => 1) (fun _ _ => by decide) h₀ hp
  have h₁ : Fits N d := fun j _ => ((Nat.sub_le ..).trans_lt (hd j)).trans (by decide)
  have ht := h.2
  rw [p.raw_vec hu (by decide) (by decide),band_vec hf (by decide),vec_mul,
    ones,vec_diff hl,band_vec h₁ (by decide),band_vec h₁ (by decide),band_vec h₁ (by decide)] at ht
  let v := fun j => rule.L*u (0*K+j)
  have hf' (j : ℕ) : 2 ≤ v j ∧ v j < 2^61 := by
    unfold v
    rw [he]
    have hg := raw_bound p.suit p.all (hv (0*K+j))
    exact ⟨(by decide +kernel : 2 ≤ rule.L * rule.vf).trans
      (Nat.mul_le_mul_left _ hg.1),
      (Nat.mul_le_mul_left _ hg.2).trans_lt (by decide +kernel)⟩
  have hmax : ∀ j<N, D j < 2^33 :=
    limit33 (v:=D) (fun j _ => (hd _).trans (by decide)) h.1.2
  have h₂ (a : ℕ) (ha : a < 3) (j : ℕ) (hj : j<K) : d (a*K+j) < 2^33 := by
    refine (Nat.sub_le ..).trans_lt (hmax _ ?_)
    unfold N K at *
    omega
  intro j hj
  have h₃ := judge_eq (fun j _ => (hf' j).1) (fun j _ => (hf' j).2)
    (h₂ 0 (by decide)) (h₂ 1 (by decide)) (h₂ 2 (by decide)) p.suit.peak ht j hj
  have hj' (a : ℕ) : d (a*K+j) ≤ den rule (expand stride W) 20 (line stride x j+a*rule.n) := by
    have h' : line stride x j+a*rule.n = line stride x (a*K+j) := by
      rw [p.stride]
      unfold N line K
      ring
    rw [h']
    exact reduced_le p.suit p.all _ _
  simp only [v,zero_mul,zero_add,he] at h₃
  have h₄ := hj' 0
  have h₅ := hj' 1
  simp only [zero_mul,zero_add,add_zero] at h₄
  rw [one_mul rule.n] at h₅
  exact row_ok p.suit p.all (hv j) h₄ h₅ (hj' 2) h₃

theorem walk (t x : ℕ) :
    (pass W t x).1 =
      vec N (fun j => den rule (expand stride W) (19+t) (line stride x j)) := by
  induction t generalizing x with
  | zero => rw [pass];exact p.pre_eq _ _
  | succ t ih =>
    rw [pass]
    dsimp only
    rw [ih,p.advance,Nat.add_assoc 19 t 1]

theorem covers (t x : ℕ) (h : (pass W t x).2 = true) :
    ∀ i<t, ∀ j<K, let y := (jump stride)^[i] x
    y%3 ≠ 0 → row rule (expand stride W) (line stride y j) = true := by
  induction t generalizing x with
  | zero => intro i hi;omega
  | succ t ih =>
    rw [pass] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    intro i hi j hj
    cases i with
    | zero =>
      have h₀ := h.2
      rw [walk p,p.advance,show 19+t+1=20+t by omega] at h₀
      exact fun h' => test_eq p x t h₀ h' j hj
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih (jump stride x) h.1 i (by omega) j hj


theorem segment (t x : ℕ) (h : (pass W t x).2 = true) : Section rule stride W x t :=
  covers p t x h

#print axioms suitable
#print axioms segment
end CollatzLocal.Frugal.Gain
end
