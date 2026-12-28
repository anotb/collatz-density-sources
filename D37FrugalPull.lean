module
public import D37FrugalPullRaw
public import D37DyadMask
public import D37FrugalTime

/-! The intermediate binary compression keeps spare positions through 8192,
and the final mask keeps exactly the first 6561. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Batch Dyad PredictJet
set_option maxRecDepth 13000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4000000

variable {t k n x r j h i : ℕ}

theorem stencils (ht : 0 < t) (hk : k < 13) (hr : r < 2^(13-(k+1))) (hj : j < 2^k) :
    let h := 2^k
    let w := t*(2*h)
    let M := spread t k
    digit M (w*r+j) = base-1 ∧ digit M (w*r+(h+j)) = 0 ∧
    digit (M <<< (64*h)) (w*r+j) = 0 ∧ digit (M <<< (64*h)) (w*r+(h+j)) = base-1 := by
  have hw : 0 < t*(2*2^k) := Nat.mul_pos ht (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have hn : t*(2*2^k)*2^(13-(k+1)) = t*8192 := by
    rw [mul_assoc t,← pow_succ',← pow_add,show k+1+(13-(k+1))=13 by omega]
    rfl
  have hm : spread t k = (base^2^k-1) * stripes (t*(2*2^k)) (2^(13-(k+1))) := by
    unfold spread
    rw [bound_pow,bound_pow,bound_pow,← hn,stripes_formula hw]
  rw [hm]
  exact block_masks ht (Nat.pow_pos (by decide)) hr hj

theorem collect_spec (ht : 0 < t) (hk : k ≤ 13) (hr : r < 2^(13-k)) (hj : j < 2^k)
    (x : ℕ) : digit (collect t k x) (t*2^k*r+j) = digit x (t*(2^k*r+j)) := by
  induction k generalizing r j with
  | zero =>
    rw [pow_zero] at hj
    rw [collect,show j=0 by omega,Nat.add_zero,Nat.add_zero,mul_assoc]
  | succ k ih =>
    have hl : 2*r+1 < 2^(13-k) := by
      rw [show 13-k=13-(k+1)+1 by omega,pow_succ]
      omega
    rw [collect,pow_succ',digit_union,digit_mask,digit_mask]
    rw [pow_succ'] at hj
    by_cases hc : j < 2^k
    · obtain ⟨h₁,_,h₂,_⟩ := stencils ht hk hr hc
      rw [h₁,h₂,Nat.and_zero,Nat.or_zero,full_mask]
      rw [show t*(2*2^k)*r+j=t*2^k*(2*r)+j by ring, ih (by omega) (by omega) hc]
      congr 2
      ring
    obtain ⟨i, hi, rfl⟩ : ∃ i, i < 2^k ∧ j=2^k+i := ⟨j-2^k,by omega,by omega⟩
    obtain ⟨_,h₁,_,h₂⟩ := stencils ht hk hr hi
    rw [h₁,h₂,Nat.and_zero,Nat.zero_or,full_mask,unshift]
    have he : (t-1)*2^k + (t*(2*2^k)*r+(2^k+i)) = t*2^k*(2*r+1)+i := by
      have : t-1+1 = t := by omega
      calc
        _ = t*2^k*(2*r)+(t-1+1)*2^k+i := by ring
        _ = _ := by rw [this];ring
    rw [he, ih (by omega) hl hi]
    congr 2
    ring


theorem five_eq (x : ℕ) :
    timesFive x = x * stripes N 5 := by
  dsimp only [timesFive]
  rw [duplicate x N,shift_eq,show stripes N 5 = 1+base^N*stripes N 4 by rfl]
  ring

theorem five (hx : x < base^N) (hj : j < 5*N) :
    digit (timesFive x) j = digit x (j%N) := by
  have e := Nat.div_add_mod j N
  have h' := digit_stripes hx (show j/N < 5 from (Nat.div_lt_iff_lt_mul (by decide)).mpr hj)
    (Nat.mod_lt j (by decide : 0<N))
  rw [e,← five_eq] at h'
  exact h'

theorem pull_spec (hx : x < base^N) (ht : 0 < t) (hu : t ≤ 4) (c : ℕ) :
    pull t c x = vec N (fun i => digit x ((t*i+c)%N)) := by
  have hb : bound N = 2^(64*N) := by rw [bound_pow,base_two,← pow_mul]
  unfold pull
  rw [hb,Nat.and_two_pow_sub_one_eq_mod,← hb,bound_pow]
  refine digits_eq (Nat.mod_lt _ (Nat.pow_pos base_pos)) fun i hi => ?_
  rw [digit_clip _ hi]
  have ht' : c%N+t*i < 5*N := by
    have := Nat.mul_le_mul_right i hu
    have := Nat.mod_lt c (by decide : 0<N)
    omega
  have ha := collect_spec ht (k:=13) le_rfl (r:=0) (by decide)
    (j:=i) (hi.trans_le (by decide)) (timesFive x >>> (64*(c%N)))
  simp only [Nat.mul_zero,zero_add] at ha
  rw [ha,unshift,five hx ht',Nat.add_comm (c%N),Nat.add_mod_mod]

theorem pull_vec {v : ℕ → ℕ} (hv : Fits N v) (ht : 0 < t) (hu : t ≤ 4) (c : ℕ) :
    pull t c (vec N v) = vec N (fun i => v ((t*i+c)%N)) := by
  rw [pull_spec (vec_lt hv) ht hu c]
  exact vec_congr fun _ _ => digit_vec hv (Nat.mod_lt _ (by decide))

theorem band_vec {v : ℕ → ℕ} (hv : Fits N v) (hj : j < 3) :
    band (vec N v) j = vec K (fun i => v (j*K+i)) := by
  have hb : bound K = 2^(64*K) := by rw [bound_pow,base_two,← pow_mul]
  rw [band,hb,Nat.and_two_pow_sub_one_eq_mod,← hb,bound_pow]
  refine digits_eq (Nat.mod_lt _ (Nat.pow_pos base_pos)) fun i hi => ?_
  have hl : j*K+i<N := by unfold N K at *; omega
  rw [digit_clip _ hi,unshift,digit_vec hv hl]

theorem shrink_vec {v : ℕ → ℕ} (hv : ∀ i<N, v i < 2^62) :
    shrink (vec N v) = vec N (fun i => v i/2^28) := by
  have hf : Fits N v := fun i hi => (hv i hi).trans (by decide)
  rw [shrink,slice_eq _ _ (by decide : 28+34≤64)]
  refine vec_congr fun i hi => ?_
  rw [digit_vec hf hi,Nat.mod_eq_of_lt (show v i/2^28<2^34 by have := hv i hi;omega)]

#print axioms pull_vec
#print axioms band_vec
#print axioms shrink_vec
end CollatzLocal.Frugal
end
