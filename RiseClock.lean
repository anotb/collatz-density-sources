module

public import Level.Five.GateNarrowThirdSmallBudget

/-!
# Inverse steps with a reserve of thirteen halvings

The upward step changes the exponent of the last inverse letter. The
other two steps append a letter of exponent one or two. Either may take
the path to a multiple of three, from which an upward step is still valid.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Rise

open FourRoute FourRoute.Ten.Tree Sprout.Square

def Active (c y : ℕ) : Prop :=
  c ≤ 13 ∧ 1 < y ∧ Odd y ∧ ∃ r E : ℕ, Trace 1 y r E ∧ 2*r+1+c ≤ E ∧
    2^E + 2*3^r*2^c ≤ 2*3^r*y

def rank (c y : ℕ) : ℕ := y * 2^(13-c)

variable {c y r E d z e : ℕ}

theorem start : Active 1 5 :=
  ⟨by decide, by decide, ⟨2, rfl⟩, 1, 4, (Trace.refl (by decide : 0 < 1)).letter
    (by decide : 1 ≤ 4) ⟨2, rfl⟩ rfl, by decide, by decide⟩

theorem Active.tall (h : Active c y) : 2^c < y := by
  obtain ⟨_,_,_,r,E,_,_,hg⟩ := h
  have := Nat.two_pow_pos E
  exact Nat.lt_of_mul_lt_mul_left (by omega : 2*3^r*2^c < 2*3^r*y)

theorem Active.paced (h : Active c y) (hc : 1 ≤ c) : Paced y := by
  obtain ⟨_,hy,ho,r,E,ht,he,hg⟩ := h
  refine ⟨hy,ho,r,E,ht,by omega,?_⟩
  have := Nat.mul_le_mul_left (2*3^r) (show 1 ≤ 2^c from Nat.one_le_two_pow)
  rw [Nat.mul_sub]
  omega

private theorem shift_trace (ht : Trace 1 y r E) (hy : 1 < y) (ho : Odd y) :
    Trace 1 (4*y+1) r (E+2) := by
  induction ht with
  | refl => omega
  | doubles _ d ih =>
    cases d with
    | zero =>
      simp only [pow_zero, one_mul, add_zero] at hy ho ⊢
      exact ih hy ho
    | succ d =>
      rw [pow_succ', mul_assoc, Nat.odd_iff] at ho
      omega
  | @letter v r E d t p hd _ he _ =>
    rw [Nat.add_assoc E d 2]
    refine p.letter (by omega) (Nat.odd_iff.mpr (by omega)) ?_
    rw [pow_add, mul_right_comm, ← he]
    ring

theorem Active.rise (h : Active c y) : Active (min 13 (c+2)) (4*y+1) := by
  obtain ⟨_,hy,ho,r,E,ht,he,hg⟩ := h
  refine ⟨min_le_left .., by omega, Nat.odd_iff.mpr (by omega), r, E+2,
    shift_trace ht hy ho, by omega, ?_⟩
  have hp : 2^min 13 (c+2) ≤ 2^c * 4 := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (min_le_right ..)
  rw [pow_add, show (2:ℕ)^2 = 4 by decide]
  calc
    _ ≤ 2^E*4 + 2*3^r*(2^c*4) := Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hp)
    _ = (2^E + 2*3^r*2^c)*4 := by ring
    _ ≤ 2*3^r*y*4 := Nat.mul_le_mul_right _ hg
    _ ≤ 2*3^r*(4*y+1) := by
      rw [mul_assoc (2*3^r), mul_comm y]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem relation_one (hy : y % 3 = 1) : 3 * child y 2 + 1 = 2^2 * y := by
  unfold child
  norm_num
  omega

theorem relation_two (hy : y % 3 = 2) : 3 * child y 1 + 1 = 2^1 * y := by
  unfold child
  norm_num
  omega

private theorem side (h : Active c y) (hc : 1 ≤ c) (hd : d ≤ 13) (he : 1 ≤ e)
    (hw : d+2 ≤ c+e) (hz : 3*z+1 = 2^e*y) : Active d z := by
  have hy : 2 < y := (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans_lt h.tall
  obtain ⟨_,_,_,r,E,ht,hs,hg⟩ := h
  have hdiv : 2 ∣ 2^e*y :=
    (dvd_pow_self 2 (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
  have hodd : Odd z := Nat.odd_iff.mpr (by omega)
  have hlarge : 1 < z := by
    have := Nat.mul_le_mul_right y (show 2 ≤ 2^e from Nat.pow_le_pow_right (by decide : 0 < 2) he)
    omega
  refine ⟨hd,hlarge,hodd,r+1,E+e,ht.letter he hodd hz,by omega,?_⟩
  have h₁ : 2^E * 2^e + 2*3^r * (2^c * 2^e) ≤ 2*3^r * (3*z+1) := by
    rw [hz, mul_comm (2^e) y, ← mul_assoc, ← mul_assoc]
    simpa only [Nat.add_mul, mul_assoc] using Nat.mul_le_mul_right (2^e) hg
  have h₂ : 1 + 3 * 2^d ≤ 2^c * 2^e := by
    have hp : 4 * 2^d ≤ 2^c * 2^e := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.two_pow_pos d
    omega
  rw [pow_add, pow_succ]
  linarith only [h₁, Nat.mul_le_mul_left (2*3^r) h₂]

theorem Active.one (h : Active c y) (hc : 1 ≤ c) (hy : y % 3 = 1) :
    Active c (child y 2) :=
  side h hc h.1 (by decide) (by omega) (relation_one hy)

theorem Active.two (h : Active c y) (hc : 1 ≤ c) (hy : y % 3 = 2) :
    Active (c-1) (child y 1) :=
  side h hc (by have := h.1; omega) (by decide) (by omega) (relation_two hy)

theorem Active.rank_rise (h : Active c y) :
    rank c y < rank (min 13 (c+2)) (4*y+1) := by
  have hp : 2^(13-c) ≤ 4 * 2^(13-min 13 (c+2)) := by
    rw [show (4:ℕ) = 2^2 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := h.1; omega)
  unfold rank
  apply (Nat.mul_le_mul_left y hp).trans_lt
  rw [← mul_assoc, mul_comm y]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)

theorem Active.rank_one (h : Active c y) (hc : 1 ≤ c) (hy : y % 3 = 1) :
    rank c y < rank c (child y 2) := by
  have : 2 < y := (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans_lt h.tall
  have he := relation_one hy
  norm_num at he
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

theorem Active.rank_two (h : Active c y) (hc : 1 ≤ c) (hy : y % 3 = 2) :
    rank c y < rank (c-1) (child y 1) := by
  have := h.1
  have := h.2.1
  have := Nat.odd_iff.mp h.2.2.1
  have he := relation_two hy
  norm_num at he
  rw [rank, rank, show 13-(c-1) = 13-c+1 by omega, pow_succ', ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

#print axioms start
#print axioms Active.paced
#print axioms Active.rise
#print axioms Active.one
#print axioms Active.two
#print axioms Active.rank_rise
#print axioms Active.rank_one
#print axioms Active.rank_two

end CollatzLocal.Narrow.Rise
end
