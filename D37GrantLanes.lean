module
public import D37GrantRaw
public import D37FrugalTime

/-! Updating the dividend and the price uses one shared bit per position. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
open Batch PredictJet
set_option maxHeartbeats 4800000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
variable {n k i : ℕ} {x c d : ℕ → ℕ}

theorem bump_le (k a : ℕ) : bump k a ≤ a := by
  have hp := Nat.two_pow_pos k
  have ht := Nat.le_mul_of_pos_right a hp
  apply Nat.le_of_lt_succ
  rw [bump,Nat.div_lt_iff_lt_mul hp,Nat.succ_mul]
  omega

theorem bump_vec (hk : k ≤ 22) (hx : ∀ j<n, x j < 2^62) :
    slice n (63-k) k (vec n x+(2^k-1)*repeatOnes n) = vec n (fun j => bump k (x j)) := by
  have big (j : ℕ) (hj : j<n) : x j + (2^k-1) < 2^63 := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk
    have := hx j hj
    omega
  have hf : Fits n (fun j => x j+(2^k-1)) := fun j hj => (big _ hj).trans (by decide)
  rw [copies,vec_sum,slice_eq _ _ (by omega : k+(63-k) ≤ 64)]
  refine vec_congr fun j hj => ?_
  rw [digit_vec hf hj]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k),← pow_add,Nat.sub_add_cancel (by omega)]
  exact big j hj

theorem rebate_le (k v : ℕ) : loss k * v / 2^32 ≤ v := by
  have h : loss k ≤ 2^32 := Nat.sub_le _ _
  have ht := Nat.mul_le_mul_right v h
  exact (Nat.div_le_div_right ht).trans (le_of_eq (Nat.mul_div_cancel_left _ (by decide)))

theorem loss_vec (k : ℕ) (hc : ∀ j<n, c j < 2^30) :
    slice n 32 32 (loss k*vec n c) = vec n (fun j => loss k*c j/2^32) := by
  have hf : Fits n (fun j => loss k*c j) := by
    intro j hj
    have h : loss k ≤ 2^32 := Nat.sub_le _ _
    exact (Nat.mul_le_mul h (hc j hj).le).trans_lt (by decide)
  rw [vec_mul,slice_eq _ _ (by decide : 32+32 ≤ 64)]
  refine vec_congr fun j hj => ?_
  rw [digit_vec hf hj]
  exact Nat.mod_eq_of_lt ((rebate_le _ _).trans_lt ((hc j hj).trans (by decide)))

theorem run_vec (hi : i ≤ 23) (hd : ∀ j<n, d j < 2^62)
    (hx : ∀ j<n, x j ≤ d j) (hc : ∀ j<n, c j < 2^30) :
    upper n (vec n d) i (vec n x) (vec n c) =
      vec n (fun j => scalar (d j) i (x j) (c j)) := by
  induction i generalizing x c with
  | zero => simp only [upper,scalar]
  | succ i ih =>
    let k := 22-i
    let v := fun j => bump k (x j)
    let l := fun j => loss k * c j/2^32
    let w := fun j => if x j + v j ≤ d j then 1 else 0
    let y := fun j => x j + v j*w j
    let a := fun j => c j - l j*w j
    have hv (j : ℕ) (hj : j<n) : x j < 2^62 := (hx _ hj).trans_lt (hd _ hj)
    have hw (j : ℕ) (_ : j<n) : w j ≤ 1 := by unfold w; split <;> decide
    have hk (j : ℕ) (hj : j<n) : x j+v j < high := by
      have := hv j hj
      have h1 : v j ≤ x j := bump_le _ _
      unfold high
      omega
    have hb : flags n (vec n d) (vec n (fun j => x j+v j)) = vec n w :=
      flags_eq (fun j hj => (hd j hj).trans (by decide)) hk
    have hℓ (j : ℕ) (hj : j<n) : l j*w j ≤ c j := by
      have hh := Nat.mul_le_mul_left (l j) (hw j hj)
      rw [Nat.mul_one] at hh
      exact hh.trans (rebate_le _ _)
    have ht : Fits n v := fun j hj =>
      (bump_le _ _).trans_lt ((hv _ hj).trans (by decide))
    have hl : Fits n l := fun j hj =>
      (rebate_le _ _).trans_lt ((hc _ hj).trans (by decide))
    have hy (j : ℕ) (hj : j<n) : y j ≤ d j := by
      unfold y w
      split <;> simp only [mul_one,mul_zero,add_zero]
      · assumption
      exact hx _ hj
    have ha (j : ℕ) (hj : j<n) : a j < 2^30 :=
      (Nat.sub_le _ _).trans_lt (hc _ hj)
    simp only [upper,bump_vec (show 22-i ≤ 22 by omega) hv,loss_vec _ hc,vec_sum]
    rw [hb, Nat.and_comm ((base-1)*vec n w),Nat.and_comm ((base-1)*vec n w)]
    change upper n _ i (vec n x + select (vec n v) (vec n w))
      (vec n c - select (vec n l) (vec n w)) = _
    rw [select_eq ht hw,select_eq hl hw,vec_sum,vec_diff hℓ,
      ih (x:=y) (c:=a) (by omega) hy ha]
    refine vec_congr fun j hj => ?_
    simp only [y,a,w,v,l,k,scalar,down]
    split <;> simp

theorem scalar_le (i x d c : ℕ) : scalar d i x c ≤ c := by
  induction i generalizing x c with
  | zero => exact le_rfl
  | succ i ih =>
    rw [scalar]
    split
    · exact (ih _ _).trans (Nat.sub_le _ _)
    exact ih _ _

#print axioms run_vec
#print axioms scalar_le
end CollatzLocal.Frugal.Gain
end
