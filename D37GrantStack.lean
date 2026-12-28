module
public import D37GrantPackRaw
public import D37GrantWalk
public import D37GrantMerge

/-! The packed invoice keeps the full end page for the next step. A successful
invoice pays for every tested column, including all three comparison bands. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain.Stack
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Pages (line line_mod)
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4000000

variable {W : ℕ → ℕ} {t x : ℕ}

def sheet (W : ℕ → ℕ) (t x : ℕ) :=
  vec N (fun j => den rule (expand stride W) t (line stride x j))

def Covered (W : ℕ → ℕ) (x : ℕ) :=
  ∀ j<K, row rule (expand stride W) (line stride x j) = true

def Account (W : ℕ → ℕ) (t x : ℕ) (r : BatchState) :=
  r.endPage = sheet W (19+t) x ∧
    (r.ok = true → Bill r.length r.u r.d r.e r.f (Section rule stride W x t))

theorem extend (hs : Section rule stride W (jump stride x) t)
    (hx : x%3 ≠ 0 → Covered W x) : Section rule stride W x (t+1) := by
  intro i hi j hj
  cases i with
  | zero => exact fun h => hx h j hj
  | succ i =>
    rw [Function.iterate_succ_apply]
    exact hs i (by omega) j hj

section
variable (p : Pages rule stride W)
include p

theorem page_lt (hx : x%3 ≠ 0) : W (x%stride)<base^N :=
  (size_eq p.suit p.range (p.within _ (Nat.mod_lt x p.pos) (p.units hx))).1

theorem fetch_eq (hx : x%3 ≠ 0) (ht : 0<t) (hu : t≤4) :
    fetch W x t = get stride W x t := by
  rw [fetch,get,Gather.Fast.pull_eq (page_lt p hx) ht hu]

theorem get_lt (hx : x%3 ≠ 0) (ht : 0<t) (hu : t≤4) :
    get stride W x t < base^N := by
  rw [get,pull_spec (page_lt p hx) ht hu]
  exact vec_lt (fun _ _ => digit_lt _ N _ (Nat.mod_lt _ (by decide)))

theorem take_eq (x : ℕ) (ht : 0<t) (hu : t≤4) :
    take W x t = read rule stride W x t := by
  rw [take,read]
  split
  next hx =>
    have ha : (4*x+1)%3 ≠ 0 := by omega
    rw [fetch_eq p ha (by decide) (by decide),
      Gather.Fast.pull_eq (get_lt p ha (by decide) (by decide)) ht hu]
  next hx => exact fetch_eq p hx ht hu

theorem value_eq (x : ℕ) : value W x = num rule stride W x := by
  rw [value,num,take_eq p _ (by decide) (by decide),take_eq p _ (by decide) (by decide)]

theorem step_eq (t x : ℕ) :
    step W x (sheet W t (jump stride x)) = sheet W (t+1) x := by
  have hl : sheet W t (jump stride x) < base^N :=
    vec_lt (fun _ _ => (den_cap p.suit p.all _ _).trans (by decide))
  rw [step,value_eq p,Gather.Fast.pull_eq hl (by decide) (by decide)]
  exact p.advance t x

theorem baseLine_eq (t x : ℕ) : baseLine W t x = sheet W t x := by
  induction t generalizing x with
  | zero => simp only [baseLine,sheet,den,vec_zero]
  | succ t ih => rw [baseLine,ih,step_eq p]

theorem pullK_eq (hx : x%3 ≠ 0) :
    Gather.Fast.pullK (x/stride) (W (x%stride)) =
    vec K (fun j => raw rule (expand stride W) (x+stride*(3*j))) := by
  rw [← vec_digit (page_lt p hx),Gather.Fast.pullK_vec (digit_lt _ N)]
  exact vec_congr fun j _ => (p.read_raw x (3*j)).symm

theorem column (x t : ℕ) (hu : x%3 ≠ 0)
    (hp : leAll N (repeatOnes N) (sheet W (20+t) x) = true)
    (hc : caps N 33 (sheet W (20+t) x) = true) :
    let d := sheet W (20+t) x - repeatOnes N
    Bill K (rule.L * Gather.Fast.pullK (x/stride) (W (x%stride)))
      (band d 0) (band d 1) (band d 2) (Covered W x) := by
  let D := fun j => den rule (expand stride W) (20+t) (line stride x j)
  let d := fun j => D j - 1
  let u := fun j => raw rule (expand stride W) (x+stride*(3*j))
  let v := fun j => rule.L*u j
  have hv (j : ℕ) : (line stride x j)%3 ≠ 0 := by rw [line_mod]; exact hu
  have he (j : ℕ) : u j = raw rule (expand stride W) (line stride x j) := by
    rw [show line stride x j=x+stride*(3*j) by unfold line; ring]
  have hd (j : ℕ) : D j < 2^34 := den_cap p.suit p.all _ _
  have h₀ (j : ℕ) (_ : j<N) : D j < high := (hd j).trans (by decide)
  rw [ones] at hp
  have hl := leAll_spec (f:=fun _ => 1) (fun _ _ => by decide) h₀ hp
  have h₁ : Fits N d := fun j _ => ((Nat.sub_le ..).trans_lt (hd j)).trans (by decide)
  have hf (j : ℕ) : 2 ≤ v j ∧ v j < 2^61 := by
    unfold v
    rw [he]
    have hg := raw_bound p.suit p.all (hv j)
    exact ⟨(by decide +kernel : 2 ≤ rule.L * rule.vf).trans
      (Nat.mul_le_mul_left _ hg.1),
      (Nat.mul_le_mul_left _ hg.2).trans_lt (by decide +kernel)⟩
  have hmax : ∀ j<N, D j < 2^33 :=
    limit33 (v:=D) (fun j _ => (hd _).trans (by decide)) hc
  have h₂ (a : ℕ) (ha : a < 3) (j : ℕ) (hj : j<K) : d (a*K+j) < 2^33 := by
    refine (Nat.sub_le ..).trans_lt (hmax _ ?_)
    unfold K at hj
    unfold N K
    omega
  dsimp only [sheet]
  rw [pullK_eq p hu,vec_mul,ones,vec_diff hl,
    band_vec h₁ (by decide),band_vec h₁ (by decide),band_vec h₁ (by decide)]
  refine ⟨v,fun j => d (0*K+j),fun j => d (1*K+j),fun j => d (2*K+j),rfl,rfl,rfl,rfl,?_,?_⟩
  · intro j hj
    exact ⟨(hf j).1,(hf j).2,h₂ 0 (by decide) j hj,h₂ 1 (by decide) j hj,h₂ 2 (by decide) j hj⟩
  intro h j hj
  have h₃ := h j hj
  have hj' (a : ℕ) : d (a*K+j) ≤ den rule (expand stride W) 20 (line stride x j+a*rule.n) := by
    have h' : line stride x j+a*rule.n = line stride x (a*K+j) := by
      rw [p.stride]
      unfold N line K
      ring
    rw [h']
    exact reduced_le p.suit p.all _ _
  simp only [Paid,v,zero_mul,zero_add,he] at h₃
  have h₄ := hj' 0
  have h₅ := hj' 1
  simp only [zero_mul,zero_add,add_zero] at h₄
  rw [one_mul rule.n] at h₅
  exact row_ok p.suit p.all (hv j) h₄ h₅ (hj' 2) h₃

theorem add_account {r : BatchState} (hs : Account W t (jump stride x) r) :
    Account W (t+1) x (add W x r) := by
  have he : step W x r.endPage = sheet W (20+t) x := by
    rw [hs.1,step_eq p,show 19+t+1=20+t by omega]
  dsimp only [add]
  rw [he]
  split
  next hx =>
    refine ⟨?_,?_⟩
    · rw [show 19+(t+1)=20+t by omega]
    · intro hr
      exact (hs.2 hr).mono fun h => extend h (fun hu => False.elim (hu hx))
  next hx =>
    refine ⟨?_,?_⟩
    · rw [show 19+(t+1)=20+t by omega]
    · intro hr
      simp only [Bool.and_eq_true] at hr
      exact (prepend (column p x t hx hr.1.2 hr.2) (hs.2 hr.1.1)).mono
        fun h => extend h.2 (fun _ => h.1)

theorem accounts (t x : ℕ) :
    Account W t x (rows W (baseLine W 19 (advance t x)) t x) := by
  induction t generalizing x with
  | zero =>
    rw [advance,rows,baseLine_eq p]
    exact ⟨rfl,fun _ => empty (fun i hi => False.elim (Nat.not_lt_zero i hi))⟩
  | succ t ih =>
    rw [advance,rows]
    exact add_account p (ih _)
end

theorem paid {W : ℕ → ℕ} {t x : ℕ} (hp : Pages rule stride W) (ht : invoice W t x = true) :
    Section rule stride W x t := by
  rw [invoice,verify,Bool.and_eq_true] at ht
  exact use_bill ((accounts hp t x).2 ht.1) ht.2

#print axioms column
#print axioms paid
end CollatzLocal.Frugal.Gain.Stack
end
