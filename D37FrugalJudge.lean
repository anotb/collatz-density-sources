module
public import D37FrugalJudgeRaw
public import D37FrugalSquare

/-! A test from the fast lanes implies the original price with all sixteen
ceilings. The additive allowance is derived once for the scalar recurrence. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (R up ceilDiv)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 5000
variable {n b z : ℕ} {u d e f : ℕ → ℕ}

theorem roundup (hz : 64*z ≤ 69*R) (i : ℕ) :
    up z i * R^i ≤ R*z^i + fee i * R^i := by
  induction i with
  | zero => simp [up,fee]
  | succ i ih =>
    have hs : up z (i+1)*R ≤ up z i*z + R := by
      rw [up,ceilDiv]
      exact (Nat.div_mul_le_self _ _).trans (by omega)
    have he : fee i*z + R ≤ fee (i+1)*R := by
      have hm := Nat.mul_le_mul_left (fee i) hz
      have h₀ : 69*fee i + 64 ≤ 64*fee (i+1) := by rw [fee]; omega
      have h₁ := Nat.mul_le_mul_right R h₀
      linarith only [hm,h₁]
    calc
      up z (i+1) * R^(i+1) = up z (i+1) * R * R^i := by rw [pow_succ',mul_assoc]
      _ ≤ (up z i*z + R)*R^i := Nat.mul_le_mul_right _ hs
      _ = up z i*R^i*z + R*R^i := by ring
      _ ≤ (R*z^i+fee i*R^i)*z + R*R^i := Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = R*z^(i+1)+(fee i*z+R)*R^i := by ring
      _ ≤ R*z^(i+1)+fee (i+1)*R*R^i :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _
      _ = _ := by rw [pow_succ' R,mul_assoc (fee (i+1))]

theorem pay (h : pow16 z ≤ 3*R) : up z 16 ≤ pow16 z + 45 := by
  have hn : z^16 ≤ pow16 z * R^15 := pow_bound z
  have hz : 64*z ≤ 69*R := by
    have hv : z^16 ≤ 289406976^16 :=
      hn.trans ((Nat.mul_le_mul_right _ h).trans (by decide +kernel))
    have hm := (Nat.pow_le_pow_iff_left (by decide : (16:ℕ) ≠ 0)).mp hv
    unfold R
    omega
  have h₀ := roundup hz 16
  rw [fee16] at h₀
  apply Nat.le_of_mul_le_mul_right _ (by decide +kernel : 0 < R^16)
  calc
    _ ≤ R*z^16 + 45*R^16 := h₀
    _ ≤ R*(pow16 z * R^15) + 45*R^16 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _
    _ = _ := by ring

theorem ceiling_eq {x y : ℕ} (hp : 1 ≤ x) (hy : 0 < y) : 1 + (x-1)/y = ceilDiv x y := by
  rw [ceilDiv,show x+y-1=x-1+1*y by omega,Nat.add_mul_div_right _ _ hy,Nat.add_comm]

theorem price_lane (hp : ∀ j<n, 1 ≤ u j) (hu : ∀ j<n, u j < high)
    (hd : ∀ j<n, d j < 2^34)
    (hh : leAll n (vec n u) (2^29*vec n d) = true) :
    ∃ a : ℕ → ℕ, upper n (vec n u) (vec n d) = vec n a ∧
      ∀ j<n, 0 < d j ∧ a j ≤ 2^32 ∧
        (a j ≤ 3*R → up (ceilDiv (u j) (d j)) 16 ≤ a j + 45) := by
  have ha (j : ℕ) (hj : j<n) : 2^29*d j < high := by
    have := hd _ hj
    unfold high
    omega
  rw [vec_mul] at hh
  have hv := leAll_spec hu ha hh
  have hn (j : ℕ) (hj : j<n) : 0 < d j := by
    have := hv j hj
    have := hp j hj
    omega
  let v := fun j => 1+(u j-1)/d j
  have hm (j : ℕ) (hj : j<n) : v j < 2^30 := by
    have hh' := hv j hj
    have hh'' := hp j hj
    have hl : (u j-1)/d j < 2^29 := (Nat.div_lt_iff_lt_mul (hn j hj)).mpr (by omega)
    unfold v
    omega
  rw [upper,quotient_eq hn (fun j hj => (ha _ hj).le) hp hv]
  rcases raised_vec hm with h|⟨h,hc⟩
  · exact ⟨_,h,fun j hj => ⟨hn _ hj,le_rfl,fun h' =>
      ((by decide +kernel : ¬ 2^32 ≤ 3*R) h').elim⟩⟩
  refine ⟨_,h,fun j hj => ⟨hn _ hj,hc _ hj,?_⟩⟩
  rw [← ceiling_eq (hp j hj) (hn j hj)]
  exact pay

theorem judge_eq (hp : ∀ j<n, 1 ≤ u j) (hu : ∀ j<n, u j < high)
    (hd : ∀ j<n, d j < 2^34) (he : ∀ j<n, e j < 2^34)
    (hf : ∀ j<n, f j < 2^34) (hb : b ≤ 3*R)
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

#print axioms pay
#print axioms judge_eq
end CollatzLocal.Frugal
end
