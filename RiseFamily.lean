module

public import RiseClock

/-!
# Counting paths through siblings

The odd integers y, 4y+1, 16y+5, ... have the same accelerated
successor. A path to 1 can visit at most one of them if y exceeds 1.
The family at y counts all their visits. The upward step restricts to
the later siblings, while a side step forces a visit to y itself.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Rise

open FourRoute.Ten.Tree Finset Five Sprout Sprout.Square
open CollatzPosDens.Level.FixedTime

def up (y : ℕ) := 4*y+1

open Classical in
noncomputable def family (N y : ℕ) : Finset ℕ :=
  (clockBand N).filter fun n => ∃ i k : ℕ, collatzAccel^[i] n = up^[k] y

variable {c y z N n i j : ℕ}

theorem mem_family : n ∈ family N y ↔
    n ∈ clockBand N ∧ ∃ i k : ℕ, collatzAccel^[i] n = up^[k] y := by
  classical
  rw [family, mem_filter]

theorem family_subset (N y : ℕ) : family N y ⊆ clockBand N :=
  fun _ h => (mem_family.mp h).1

private theorem up_subset (N y : ℕ) : family N (4*y+1) ⊆ family N y := by
  intro n hn
  obtain ⟨hm,i,k,he⟩ := mem_family.mp hn
  refine mem_family.mpr ⟨hm,i,k+1,?_⟩
  rw [Function.iterate_succ_apply]
  exact he

theorem rise_count (N y : ℕ) : (family N (4*y+1)).card ≤ (family N y).card :=
  card_le_card (up_subset N y)

/-- At a unit with positive reserve one can use the branch at y itself. -/
theorem family_direct (h : Active c y) (hc : 1 ≤ c) (hu : ¬ 3 ∣ y) (hN : 2^9*y ≤ N) :
    0 < (family N y).card := by
  refine (paced_pos (h.paced hc) hu hN).trans_le (card_le_card ?_)
  intro n hn
  obtain ⟨hm,i,hi⟩ := mem_branch.mp hn
  exact mem_family.mpr ⟨hm,i,0,hi.reaches⟩

/-- One or two upward steps supply a unit with at least one spare halving. -/
theorem family_pos (h : Active c y) (hN : 2^15*y ≤ N) : 0 < (family N y).card := by
  have hy := h.2.1
  by_cases hd : 3 ∣ 4*y+1
  · refine (family_direct h.rise.rise (by omega) (by omega) ?_).trans_le
      ((rise_count N (4*y+1)).trans (rise_count N y))
    norm_num at hN ⊢
    omega
  · refine (family_direct h.rise (by omega) hd ?_).trans_le (rise_count N y)
    norm_num at hN ⊢
    omega

private theorem up_le (k y : ℕ) : y ≤ up^[k] y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', up]
    omega

private theorem same_next (y : ℕ) : collatzAccel (4*y+1) = collatzAccel y := by
  rw [collatzAccel_eq_oddPart, collatzAccel_eq_oddPart,
    show 3*(4*y+1)+1 = 2*(2*(3*y+1)) by omega,
    oddPart_two_mul (by positivity), oddPart_two_mul (by positivity)]

private theorem sibling_next (k y : ℕ) : collatzAccel (up^[k] y) = collatzAccel y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', up, same_next, ih]

/-- If two visits have the same successor then the later state is
periodic. It must be 1 because the orbit eventually reaches 1. -/
private theorem later_one (hn : n ∈ clockBand N) (hij : i < j)
    (he : collatzAccel (collatzAccel^[i] n) = collatzAccel (collatzAccel^[j] n)) :
    collatzAccel^[j] n = 1 := by
  have hd : 0 < j-i := Nat.sub_pos_of_lt hij
  have loop : collatzAccel^[j-i] (collatzAccel^[j] n) = collatzAccel^[j] n := by
    have eq : collatzAccel^[j-i] (collatzAccel^[j] n) =
        collatzAccel^[j-i] (collatzAccel^[i] n) := by
      rw [← Nat.sub_add_cancel hd, Function.iterate_succ_apply, Function.iterate_succ_apply,
        he]
    rw [eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  obtain ⟨_,_,_,_,r,_,hr⟩ := mem_filter.mp hn
  have repeated : collatzAccel^[(j-i)*r] (collatzAccel^[j] n) = collatzAccel^[j] n := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed loop r
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    ((Nat.le_mul_of_pos_left r hd).trans (Nat.le_add_right _ j))
  rw [← Function.iterate_add_apply, hk, Nat.add_comm r, Function.iterate_add_apply, hr,
    Function.iterate_fixed (show collatzAccel 1 = 1 by decide +kernel)] at repeated
  exact repeated.symm

private theorem split_at (N : ℕ) (hy : 1 < y) (hz : collatzAccel z = y) :
    (family N (4*y+1)).card + (family N z).card ≤ (family N y).card := by
  have hit {n : ℕ} (hn : n ∈ family N z) : ∃ j : ℕ, collatzAccel^[j] n = y := by
    obtain ⟨_,j,k,he⟩ := mem_family.mp hn
    exact ⟨j+1,by rw [Function.iterate_succ_apply', he, sibling_next, hz]⟩
  have side : family N z ⊆ family N y := by
    intro n hn
    obtain ⟨j,hj⟩ := hit hn
    exact mem_family.mpr ⟨family_subset _ _ hn,j,0,hj⟩
  have hd : Disjoint (family N (4*y+1)) (family N z) := by
    refine disjoint_left.mpr fun n hn hs => ?_
    obtain ⟨hm,i,k,hi⟩ := mem_family.mp hn
    obtain ⟨j,hj⟩ := hit hs
    have he : collatzAccel (collatzAccel^[i] n) = collatzAccel (collatzAccel^[j] n) := by
      rw [hi, hj, sibling_next, same_next]
    have hl := up_le k (4*y+1)
    rcases lt_trichotomy i j with lt | eq | gt
    · have := later_one hm lt he
      omega
    · subst i
      omega
    · have := later_one hm gt he.symm
      omega
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (up_subset N y) side)

theorem split_one (N : ℕ) (h : Active c y) (hy : y % 3 = 1) :
    (family N (4*y+1)).card + (family N (child y 2)).card ≤ (family N y).card := by
  apply split_at N h.2.1
  have := h.2.1
  rw [collatzAccel_eq_oddPart, relation_one hy, pow_two, mul_assoc,
    oddPart_two_mul (by positivity), oddPart_two_mul (by omega), oddPart_of_odd h.2.2.1]

theorem split_two (N : ℕ) (h : Active c y) (hy : y % 3 = 2) :
    (family N (4*y+1)).card + (family N (child y 1)).card ≤ (family N y).card := by
  apply split_at N h.2.1
  have := h.2.1
  rw [collatzAccel_eq_oddPart, relation_two hy, pow_one,
    oddPart_two_mul (by omega), oddPart_of_odd h.2.2.1]

#print axioms family_subset
#print axioms rise_count
#print axioms family_direct
#print axioms family_pos
#print axioms split_one
#print axioms split_two

end CollatzLocal.Narrow.Rise
end
