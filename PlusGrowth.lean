module
public import RenewGrowth
public import PlusRows

/-!
# Growth from an arbitrary inverse subtree

The stopping boundary and the invariant on the way to the boundary
are independent of the prices. This permits a second inverse tree to
start at a member of an earlier cut with time left on its clock.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open Rise FourRoute.Ten.Tree Finset Five CollatzPosDens.Level.FixedTime
open Renew (Harvest Cut Active_return)

set_option exponentiation.threshold 1000

variable {m n f c y : ℕ} {p : Prices m n} {w : ℕ → ℕ → ℕ}

theorem Table.zero (t : Table p w f) (hc : c ≤ 13) (hy : y % 3 = 0) :
    268435456 * w c y ≤ p.a * w (min 13 (c+2)) (4*y+1) := by
  have r := (t.rows c (y/3) hc).1
  rwa [show 3*(y/3) = y by omega, show 12*(y/3)+1 = 4*y+1 by omega] at r

theorem Table.one (t : Table p w f) (hc : c ≤ 13) (hy : y % 3 = 1) :
    268435456 * w c y ≤ p.a * w (min 13 (c+2)) (4*y+1) +
      (if c = 0 then 0 else p.b * w c (child y 2)) := by
  have r := (t.rows c (y/3) hc).2.1
  rwa [show 3*(y/3)+1 = y by omega, show 12*(y/3)+5 = 4*y+1 by omega,
    show 4*(y/3)+1 = child y 2 by unfold child; omega] at r

theorem Table.two (t : Table p w f) (hc : c ≤ 13) (hy : y % 3 = 2) :
    268435456 * w c y ≤ p.a * w (min 13 (c+2)) (4*y+1) +
      (if c = 0 then 0 else p.d * w (c-1) (child y 1)) := by
  have r := (t.rows c (y/3) hc).2.2
  rwa [show 3*(y/3)+2 = y by omega, show 12*(y/3)+9 = 4*y+1 by omega,
    show 2*(y/3)+1 = child y 1 by unfold child; omega] at r

/-- An invariant to carry from any proposed root to the stopping set. -/
structure Walk (X B : ℕ) (S : ℕ → ℕ → Prop) (Q : ℕ → Prop) : Prop where
  active : ∀ ⦃c y⦄, S c y → Active c y
  stop : ∀ ⦃c y⦄, S c y → X ≤ B*(3*y+1) → Q y
  rise : ∀ ⦃c y⦄, S c y → B*(3*y+1) < X → S (min 13 (c+2)) (4*y+1)
  one : ∀ ⦃c y⦄, S c y → B*(3*y+1) < X → 1 ≤ c → y % 3 = 1 → S c (child y 2)
  two : ∀ ⦃c y⦄, S c y → B*(3*y+1) < X → 1 ≤ c → y % 3 = 2 → S (c-1) (child y 1)

variable {X B U : ℕ} {S : ℕ → ℕ → Prop} {Q : ℕ → Prop}

private theorem leaf (path : Walk X B S Q) (hs : S c y) (hl : X ≤ B*(3*y+1))
    (hw : w c y ≤ U) : Harvest m n X (B^m * U^n) Q y (w c y) := by
  refine ⟨{y}, Cut.singleton (Active_return (path.active hs)) (path.stop hs hl),?_⟩
  unfold Renew.Estimate
  rw [card_singleton,one_pow,mul_one,mul_right_comm]
  rw [← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hl m) (Nat.pow_le_pow_left hw n)

private theorem tree (t : Table p w f) (path : Walk X B S Q) (hb : 0 < B)
    (hu : ∀ d z, d ≤ 13 → w d z ≤ U) (k : ℕ) :
    ∀ c y : ℕ, X*2^13 ≤ rank c y + k → S c y →
      Harvest m n X (B^m * U^n) Q y (w c y) := by
  induction k with
  | zero =>
    intro c y hk hs
    have hr : rank c y ≤ y * 2^13 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    have := Nat.le_mul_of_pos_left (3*y+1) hb
    exact leaf path hs (by omega) (hu c y (path.active hs).1)
  | succ k ih =>
    intro c y hk hs
    have h := path.active hs
    rcases le_or_gt X (B*(3*y+1)) with hlo | hgo
    · exact leaf path hs hlo (hu c y h.1)
    have top := ih _ _ (by have := h.rank_rise; omega) (path.rise hs hgo)
    rcases show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega with hy | hy | hy
    · exact top.rise (by decide) p.rise (t.zero h.1 hy)
    · have hr := t.one h.1 hy
      rcases Nat.eq_zero_or_pos c with hc | hc
      · rw [ite_eq_left hc,add_zero] at hr
        exact top.rise (by decide) p.rise hr
      rw [ite_eq_right hc.ne'] at hr
      have he := relation_one hy
      have side := ih _ _ (by have := h.rank_one hc hy; omega) (path.one hs hgo hc hy)
      exact top.split side h.2.1 (Renew.step_one h.2.2.1 hy) (by omega)
        (by decide) (by decide) p.rise p.one hr
    · have hr := t.two h.1 hy
      rcases Nat.eq_zero_or_pos c with hc | hc
      · rw [ite_eq_left hc,add_zero] at hr
        exact top.rise (by decide) p.rise hr
      rw [ite_eq_right hc.ne'] at hr
      have he := relation_two hy
      have side := ih _ _ (by have := h.rank_two hc hy; omega) (path.two hs hgo hc hy)
      exact top.split side h.2.1 (Renew.step_two h.2.2.1 hy) (by omega)
        (by decide) (by decide) p.rise p.two hr

theorem Table.grow (t : Table p w f) (path : Walk X B S Q) (hb : 0 < B)
    (hu : ∀ d z, d ≤ 13 → w d z ≤ U) (hs : S c y) :
    ∃ A : Finset ℕ, Cut Q y A ∧ X^m * w c y ^ n ≤ B^m * U^n * (3*y+1)^m * A.card^n :=
  tree t path hb hu (X*2^13) c y (Nat.le_add_left ..) hs

private theorem room {N : ℕ} (h : Active c y) (hc : 1 ≤ c)
    (hn : 2^9*(4*y+1) ≤ N) : 0 < (family N y).card := by
  by_cases hu : 3 ∣ y
  · exact (family_direct h.rise (by omega) (by omega) hn).trans_le (rise_count N y)
  exact family_direct h hc hu (by omega)

theorem band_path (N : ℕ) :
    Walk (3*N) 8192 (fun c y => Active c y ∧ 0 < (family N y).card)
      (fun z => 0 < (family N z).card) := by
  refine ⟨fun _ _ h => h.1, fun _ _ h _ => h.2, ?_, ?_, ?_⟩
  · intro c y h hn
    exact ⟨h.1.rise,room h.1.rise (by omega) (by omega)⟩
  · intro c y h hn hc hy
    have := relation_one hy
    exact ⟨h.1.one hc hy,room (h.1.one hc hy) hc (by omega)⟩
  · intro c y h hn hc hy
    have := relation_two hy
    exact ⟨h.1.two hc hy,
      (room (h.1.two hc hy).rise (by omega) (by omega)).trans_le (rise_count N _)⟩

theorem cut_bound {C : ℕ} (cert : Certificate p f)
    (hC : 8192^m * f^n * 16^m ≤ 2^C * 3^m) (N : ℕ) (h : 2^18 ≤ N) :
    ∃ A : Finset ℕ, Cut (fun z => 0 < (family N z).card) 5 A ∧ N^m ≤ 2^C * A.card^n := by
  obtain ⟨w,t⟩ := cert
  obtain ⟨A,ha,hg⟩ := t.grow (band_path N) (by decide) t.bound
    (show Active 1 5 ∧ 0 < (family N 5).card from ⟨start,family_pos start (by omega)⟩)
  refine ⟨A,ha,?_⟩
  have wt : 0 < w 1 5 := t.tip
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^m * w 1 5 ^ n)
  calc
    _ = (3*N)^m * w 1 5 ^ n := by rw [mul_pow]; ring
    _ ≤ 8192^m * (f * w 1 5)^n * 16^m * A.card^n := hg
    _ = 8192^m * f^n * 16^m * (w 1 5 ^ n * A.card^n) := by rw [mul_pow]; ring
    _ ≤ (2^C * 3^m) * (w 1 5 ^ n * A.card^n) := Nat.mul_le_mul_right _ hC
    _ = _ := by ring

theorem power_of_certificate {C : ℕ} (cert : Certificate p f)
    (hC : 8192^m * f^n * 16^m ≤ 2^C * 3^m) (N : ℕ) (h : 2^18 ≤ N) :
    N^m ≤ 2^C * (clockBand N).card^n := by
  obtain ⟨A,ha,hg⟩ := cut_bound cert hC N h
  exact hg.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ha.apart.count ha.good) n))

#print axioms Table.grow
#print axioms band_path
#print axioms cut_bound
#print axioms power_of_certificate
end CollatzLocal.Narrow.RangePlus
end
