module

public import RenewHarvest
public import RenewKernel

/-!
# A 37/43 lower bound from the rescaled rows

Each leaf of the cut supports a member of the original clock band.
Incomparability keeps those members distinct. The exponent 739 is
13·37 + 6·43. The root height contributes at most 90 more bits.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Rise FourRoute.Ten.Tree Finset Five CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 1000

variable {w : ℕ → ℕ → ℕ} {c y : ℕ}

theorem Table.zero (t : Table w) (hc : c ≤ 13) (hy : y % 3 = 0) :
    262144 * w c y ≤ 79522 * w (min 13 (c+2)) (4*y+1) := by
  have r := (t.rows c (y/3) hc).1
  rwa [show 3*(y/3) = y by omega, show 12*(y/3)+1 = 4*y+1 by omega] at r

theorem Table.one (t : Table w) (hc : c ≤ 13) (hy : y % 3 = 1) :
    262144 * w c y ≤ 79522 * w (min 13 (c+2)) (4*y+1) +
      (if c = 0 then 0 else 204660 * w c (child y 2)) := by
  have r := (t.rows c (y/3) hc).2.1
  rwa [show 3*(y/3)+1 = y by omega, show 12*(y/3)+5 = 4*y+1 by omega,
    show 4*(y/3)+1 = child y 2 by unfold child; omega] at r

theorem Table.two (t : Table w) (hc : c ≤ 13) (hy : y % 3 = 2) :
    262144 * w c y ≤ 79522 * w (min 13 (c+2)) (4*y+1) +
      (if c = 0 then 0 else 371586 * w (c-1) (child y 1)) := by
  have r := (t.rows c (y/3) hc).2.2
  rwa [show 3*(y/3)+2 = y by omega, show 12*(y/3)+9 = 4*y+1 by omega,
    show 2*(y/3)+1 = child y 1 by unfold child; omega] at r


theorem step_one (ho : Odd y) (hy : y % 3 = 1) :
    collatzAccel (child y 2) = y := by
  have := ho.pos
  rw [collatzAccel_eq_oddPart, relation_one hy, pow_two, mul_assoc,
    oddPart_two_mul (by positivity), oddPart_two_mul (by omega), oddPart_of_odd ho]

theorem step_two (ho : Odd y) (hy : y % 3 = 2) :
    collatzAccel (child y 1) = y := by
  have := ho.pos
  rw [collatzAccel_eq_oddPart, relation_two hy, pow_one,
    oddPart_two_mul (by omega), oddPart_of_odd ho]

private theorem room {N : ℕ} (h : Active c y) (hc : 1 ≤ c)
    (hn : 2^9*(4*y+1) ≤ N) : 0 < (family N y).card := by
  by_cases hu : 3 ∣ y
  · exact (family_direct h.rise (by omega) (by omega) hn).trans_le (rise_count N y)
  exact family_direct h hc hu (by omega)

private theorem tree (t : Table w) (N k : ℕ) :
    ∀ c y : ℕ, N ≤ rank c y + k → Active c y → 0 < (family N y).card →
      Harvest 37 43 (3*N) (2^739 * w 1 5 ^ 43) (fun z => 0 < (family N z).card) y (w c y) := by
  induction k with
  | zero =>
    intro c y hk h hn
    have hr : rank c y ≤ y * 2^13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    exact Harvest.stop (B:=13) (L:=6) (Active_return h) hn (by omega) (t.bound c y h.1)
  | succ k ih =>
    intro c y hk h hn
    by_cases hgo : 2^13*(3*y+1) ≤ 3*N
    · have top := ih _ _ (by have := h.rank_rise; omega) h.rise
        (room h.rise (by omega) (by omega))
      rcases show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega with hy | hy | hy
      · exact top.rise (by decide) prices.1 (t.zero h.1 hy)
      · have hr := t.one h.1 hy
        rcases Nat.eq_zero_or_pos c with hc | hc
        · rw [ite_eq_left hc,add_zero] at hr
          exact top.rise (by decide) prices.1 hr
        rw [ite_eq_right hc.ne'] at hr
        have he := relation_one hy
        have side := ih _ _ (by have := h.rank_one hc hy; omega) (h.one hc hy)
          (room (h.one hc hy) hc (by omega))
        exact top.split side h.2.1 (step_one h.2.2.1 hy) (by omega)
          (by decide) (by decide) prices.1 prices.2.1 hr
      · have hr := t.two h.1 hy
        rcases Nat.eq_zero_or_pos c with hc | hc
        · rw [ite_eq_left hc,add_zero] at hr
          exact top.rise (by decide) prices.1 hr
        rw [ite_eq_right hc.ne'] at hr
        have he := relation_two hy
        have side := ih _ _ (by have := h.rank_two hc hy; omega) (h.two hc hy)
          ((room (h.two hc hy).rise (by omega) (by omega)).trans_le (rise_count N _))
        exact top.split side h.2.1 (step_two h.2.2.1 hy) (by omega)
          (by decide) (by decide) prices.1 prices.2.2 hr
    exact Harvest.stop (B:=13) (L:=6) (Active_return h) hn (le_of_not_ge hgo) (t.bound c y h.1)

/-- The bound is witnessed by disjoint inverse subtrees. -/
theorem cut_bound (cert : Certificate) (N : ℕ) (h : 2^18 ≤ N) :
    ∃ A : Finset ℕ, Cut (fun z => 0 < (family N z).card) 5 A ∧ N^37 ≤ 2^829 * A.card^43 := by
  obtain ⟨_,t⟩ := cert
  have ht := tree t N N 1 5 (Nat.le_add_left ..) start (family_pos start (by omega))
  exact ht.root t.tip (by decide +kernel)

theorem power_of_certificate (cert : Certificate) (N : ℕ) (h : 2^18 ≤ N) :
    N^37 ≤ 2^829 * (clockBand N).card^43 := by
  obtain ⟨A,ha,hg⟩ := cut_bound cert N h
  exact hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ha.apart.count ha.good) 43))

#print axioms step_one
#print axioms step_two
#print axioms cut_bound
#print axioms power_of_certificate

end CollatzLocal.Narrow.Renew
end
