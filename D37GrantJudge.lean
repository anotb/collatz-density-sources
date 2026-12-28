module
public import D37GrantLanes
public import D37GrantLaw

/-! One packed upper bound gives all three scalar pressure comparisons. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (R up ceilDiv)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 5000
variable {n b : ℕ} {u d e f : ℕ → ℕ}

theorem price_lane (hp : ∀ j<n, 2 ≤ u j) (hu : ∀ j<n, u j < 2^61)
    (hd : ∀ j<n, d j < 2^33)
    (hh : leAll n (vec n u + vec n d - repeatOnes n) (upperBase*vec n d) = true) :
    ∃ a : ℕ → ℕ, test n (vec n u) (vec n d) = vec n a ∧
      ∀ j<n, 0 < d j ∧ a j ≤ 2^32 ∧
        (a j ≤ 3*R → up (ceilDiv (u j) (d j)) 16 ≤ a j + 45) := by
  let den := fun j => upperBase * d j
  let x := fun j => u j + d j - 1
  have hden (j : ℕ) (hj : j<n) : den j < 2^62 := by
    have := hd j hj
    unfold den upperBase
    omega
  have hx (j : ℕ) (hj : j<n) : x j < high := by
    have := hd j hj
    have := hu j hj
    unfold x high
    omega
  have hp' (j : ℕ) (hj : j<n) : 1 ≤ u j + d j := by have := hp j hj; omega
  rw [vec_sum,ones,vec_diff hp',vec_mul] at hh
  have hle : ∀ j<n, x j ≤ den j :=
    leAll_spec hx (fun j hj => (hden j hj).trans (by decide)) hh
  refine ⟨fun j => cost (u j) (d j),?_,?_⟩
  · rw [test,vec_mul,vec_sum,ones,vec_diff hp',vec_mul]
    exact run_vec (by decide) hden hle (fun _ _ => initial)
  intro j hj
  have hv := hle j hj
  have h₀ : 0 < d j := by
    have := hp j hj
    unfold x den upperBase at hv
    omega
  exact ⟨h₀,(scalar_le ..).trans (initial.le.trans (by decide)),cost_ok h₀ hv⟩

theorem judge_eq (hp : ∀ j<n, 2 ≤ u j) (hu : ∀ j<n, u j < 2^61)
    (hd : ∀ j<n, d j < 2^33) (he : ∀ j<n, e j < 2^33)
    (hf : ∀ j<n, f j < 2^33) (hb : b ≤ 3*R)
    (h : judge n b (vec n u) (vec n d) (vec n e) (vec n f) = true) :
    ∀ j<n, 0 < d j ∧ 0 < e j ∧ 0 < f j ∧ up (ceilDiv (u j) (d j)) 16 +
       up (ceilDiv (u j) (e j)) 16 + up (ceilDiv (u j) (f j)) 16 ≤ b := by
  simp only [judge,Bool.and_eq_true] at h
  obtain ⟨a,ha,aa⟩ := price_lane hp hu hd h.1.1.1
  obtain ⟨c,hc,cc⟩ := price_lane hp hu he h.1.1.2
  obtain ⟨g,hg,gg⟩ := price_lane hp hu hf h.1.2
  have hh := h.2
  rw [ha,hc,hg,copies,copies,vec_sum,vec_sum,vec_sum] at hh
  have hl (j : ℕ) (hj : j<n) : a j + c j + g j + 135 < high := by
    have := (aa j hj).2.1
    have := (cc j hj).2.1
    have := (gg j hj).2.1
    unfold high
    omega
  intro j hj
  have h₀ := leAll_spec hl (g:=fun _ => b)
      (fun _ _ => hb.trans_lt (by decide +kernel)) hh j hj
  change a j+c j+g j+135 ≤ b at h₀
  obtain ⟨ap,_,a₁⟩ := aa j hj
  obtain ⟨cp,_,c₁⟩ := cc j hj
  obtain ⟨gp,_,g₁⟩ := gg j hj
  exact ⟨ap,cp,gp,by
    have := a₁ (by omega)
    have := c₁ (by omega)
    have := g₁ (by omega)
    omega⟩

#print axioms price_lane
#print axioms judge_eq
end CollatzLocal.Frugal.Gain
end
