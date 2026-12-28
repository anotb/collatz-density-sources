module
public import D37FrugalPull
public import D37FrugalOrbitRaw

/-! Affine access to natural first-child coordinates and the exact one-step
updates of the discounted denominators. -/
@[expose] public section
namespace CollatzLocal.Frugal
open Batch PredictJet
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile
set_option maxHeartbeats 3400000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4000000

variable {c : Config} {s z x n t : ℕ} {W : ℕ → ℕ}

structure Pages (c : Config) (s : ℕ) (W : ℕ → ℕ) : Prop where
  suit : Suitable c
  stride : c.n = s*N
  range : c.vf ≤ c.vmax
  triple : s % 3 = 0
  within : ∀ i<s, i%3 ≠ 0 → size c (W i) = true

theorem size_eq {a : ℕ} (hs : Suitable c) (hr : c.vf ≤ c.vmax) (h : size c a = true) :
    a < base^N ∧ ∀ j<N, c.vf ≤ digit a j ∧ digit a j ≤ c.vmax := by
  simp only [size,caps,Bool.and_eq_true,beq_iff_eq] at h
  have he := h.1.1
  rw [copies] at he
  have hm : a ≤ vec N (fun _ => 2^34-1) := by
    conv => lhs;rw [← he]
    exact Nat.and_le_right
  have hb : a < base^N := hm.trans_lt (vec_lt (const_fits (by decide)))
  have hx (j : ℕ) (hj : j<N) : digit a j < high := by
    have h' := congrArg (fun t => digit t j) he
    rw [digit_mask,digit_vec (const_fits (by decide : 2^34-1<base)) hj] at h'
    have ht : digit a j &&& (2^34-1) ≤ 2^34-1 := Nat.and_le_right
    rw [h'] at ht
    exact ht.trans_lt (by decide)
  -- Both comparisons refer to the very same uncompressed digits.
  have h₁ := h.1.2
  have h₂ := h.2
  rw [copies,← vec_digit hb] at h₁ h₂
  have hu := leAll_spec hx (g:=fun _ => c.vmax)
      (fun _ _ => hs.cap.trans_lt (by decide)) h₂
  have hl : c.vf < high := hr.trans_lt (hs.cap.trans_lt (by decide))
  exact ⟨hb,fun j hj => ⟨leAll_spec (f:=fun _ => c.vf) (fun _ _ => hl) hx h₁ j hj,hu j hj⟩⟩

namespace Pages
variable (p : Pages c s W)

include p

theorem pos : 0 < s := by
  have h := p.suit.pos
  rw [p.stride] at h
  by_contra! ht
  rw [show s=0 by omega,zero_mul] at h
  omega

theorem units (hz : z%3 ≠ 0) : z%s%3 ≠ 0 := by
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero p.triple)]
  exact hz

omit p in
theorem val_eq (s : ℕ) (W : ℕ → ℕ) (z : ℕ) :
    expand s W z = digit (W (z%s)) (z/s) := by
  rw [expand,digit,Nat.shiftRight_eq_div_pow,base_two,← pow_mul]

theorem all : Bounded c (expand s W) := by
  intro z hz hu
  have hm := p.within _ (Nat.mod_lt z p.pos) (p.units hu)
  rw [val_eq]
  apply (size_eq p.suit p.range hm).2
  rw [p.stride,Nat.mul_comm] at hz
  exact (Nat.div_lt_iff_lt_mul p.pos).mpr hz

theorem read_raw (z : ℕ) (t : ℕ) :
    raw c (expand s W) (z+s*t) = digit (W (z%s)) ((t+z/s)%N) := by
  rw [raw,val_eq,p.stride,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),
    Nat.add_mul_mod_self_left,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ p.pos,Nat.add_comm (z/s)]

theorem raw_vec (hu : z%3 ≠ 0) (ht : 0<t) (ht' : t ≤ 4) :
    get s W z t = vec N (fun j => raw c (expand s W) (z+s*(t*j))) := by
  have h := p.within _ (Nat.mod_lt z p.pos) (p.units hu)
  rw [get,pull_spec (size_eq p.suit p.range h).1 ht ht']
  exact vec_congr fun j _ => (p.read_raw z (t*j)).symm

theorem raw_step (z i : ℕ) :
    raw c (expand s W) (z+s*(i%N)) = raw c (expand s W) (z+s*i) := by
  rw [p.read_raw,p.read_raw,Nat.mod_add_mod]

theorem read_vec (z : ℕ) (ht : 0<t) (hu : t ≤ 4) :
    read c s W z t = vec N (fun j => readLower c (expand s W) (z+s*(t*j))) := by
  have e (j : ℕ) : (z+s*(t*j))%3 = z%3 := by
    simp [Nat.add_mod,Nat.mul_mod,p.triple]
  rw [read]
  split
  next hz =>
    have hw : (4*z+1)%3 ≠ 0 := by omega
    let q := fun i => raw c (expand s W) (4*z+1+s*(4*i))
    have hq (i : ℕ) : q i ≤ 2^32 := by
      have h : (4*z+1+s*(4*i))%3 ≠ 0 := by
        rw [Nat.add_mod,Nat.mul_mod s, p.triple]
        simpa using hw
      exact (raw_bound p.suit p.all h).2.trans p.suit.cap
    have hf : Fits N q := fun i _ => (hq i).trans_lt (by decide)
    have hg (i : ℕ) (_ : i<N) : c.a * q ((t*i+0)%N) < 2^62 :=
      (Nat.mul_le_mul p.suit.a (hq _)).trans_lt (by decide)
    rw [p.raw_vec hw (by decide) (by decide),pull_vec hf ht hu,vec_mul,shrink_vec hg]
    refine vec_congr fun i _ => ?_
    rw [readLower,e i,ite_eq_left hz]
    unfold q
    rw [Nat.add_zero (t*i), ← p.raw_step (4*z+1) (4*((t*i)%N)), Nat.mul_mod_mod, p.raw_step,
      show 4*(z+s*(t*i))+1=4*z+1+s*(4*(t*i)) by ring]
    rfl
  next hz =>
    rw [p.raw_vec hz ht hu]
    exact vec_congr fun i _ => by rw [readLower,e i,ite_eq_right hz]

theorem num_vec (x : ℕ) :
    num c s W x = vec N (fun j => numerator c (expand s W) (x+3*s*j)) := by
  have h (j : ℕ) : (x+3*s*j)%3=x%3 := by rw [mul_assoc,Nat.add_mul_mod_self_left]
  have g (j : ℕ) : (x+3*s*j)/3=x/3+s*j := by
    rw [mul_assoc,Nat.add_mul_div_left _ _ (by decide)]
  unfold num
  split
  next ha =>
    rw [p.read_vec _ (by decide) (by decide),vec_mul]
    exact vec_congr fun j _ => by
      rw [numerator,h,ite_eq_left ha,g,show 4*(x/3+s*j)+1=4*(x/3)+1+s*(4*j) by ring]
  next ha =>
    split
    next hb =>
      rw [p.read_vec _ (by decide) (by decide),vec_mul]
      exact vec_congr fun j _ => by
        rw [numerator,h,ite_eq_right ha,ite_eq_left hb,g,show 2*(x/3+s*j)+1=2*(x/3)+1+s*(2*j) by ring]
    next hb =>
      rw [← vec_zero N]
      exact vec_congr fun j _ => by rw [numerator,h,ite_eq_right ha,ite_eq_right hb]

#print axioms all
#print axioms num_vec
end Pages
end CollatzLocal.Frugal
end
