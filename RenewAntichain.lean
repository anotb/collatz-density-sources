module

public import RiseFamily
import all RiseFamily

/-!
# Incomparable receivers in the inverse tree

A stem consists of a vertex and its later siblings. Its side subtree
must visit that vertex. Its rise subtree must visit a later sibling.
A path ending at one cannot do both. This applies to the complete
path, regardless of the time of either visit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Rise Finset Five FourRoute.Ten.Tree CollatzPosDens.Level.FixedTime

def Reaches (x : ℕ) : Prop := ∃ r : ℕ, collatzAccel^[r] x = 1
def Stem (x y : ℕ) : Prop := ∃ i k : ℕ, collatzAccel^[i] x = up^[k] y

/-- No successful orbit can visit two different stems of the set. -/
def Apart (A : Finset ℕ) : Prop :=
  ∀ ⦃y⦄, y ∈ A → ∀ ⦃z⦄, z ∈ A → ∀ ⦃x⦄, Reaches x → Stem x y → Stem x z → y = z

structure Cut (Q : ℕ → Prop) (y : ℕ) (A : Finset ℕ) : Prop where
  good : ∀ ⦃z⦄, z ∈ A → Q z
  ends : ∀ ⦃z⦄, z ∈ A → Reaches z
  below : ∀ ⦃z⦄, z ∈ A → ∀ ⦃x⦄, Stem x z → Stem x y
  apart : Apart A

variable {A B : Finset ℕ} {Q : ℕ → Prop} {i j x y z N c : ℕ}

theorem in_band (hx : x ∈ clockBand N) : Reaches x := by
  obtain ⟨_,_,_,_,r,_,hr⟩ := mem_filter.mp hx
  exact ⟨r,hr⟩

theorem Active_return (h : Active c y) : Reaches y := by
  obtain ⟨_,_,ho,r,_,ht,_⟩ := h
  exact ⟨r,ht.accel (by decide : Odd (1 : ℕ)) ho⟩

theorem Stem.self (y : ℕ) : Stem y y := ⟨0,0,rfl⟩

theorem Stem.rise (h : Stem x (4*y+1)) : Stem x y := by
  obtain ⟨i,k,he⟩ := h
  refine ⟨i,k+1,?_⟩
  rw [Function.iterate_succ_apply]
  exact he

theorem Stem.hit (h : Stem x z) (hz : collatzAccel z = y) :
    ∃ j, collatzAccel^[j] x = y := by
  obtain ⟨j,k,he⟩ := h
  exact ⟨j+1,by rw [Function.iterate_succ_apply', he, Rise.sibling_next, hz]⟩

theorem Stem.side (h : Stem x z) (hz : collatzAccel z = y) : Stem x y := by
  obtain ⟨j,he⟩ := h.hit hz
  exact ⟨j,0,he⟩

private theorem later (hx : Reaches x) (hij : i < j)
    (he : collatzAccel (collatzAccel^[i] x) = collatzAccel (collatzAccel^[j] x)) :
    collatzAccel^[j] x = 1 := by
  have hd : 0 < j-i := Nat.sub_pos_of_lt hij
  have loop : collatzAccel^[j-i] (collatzAccel^[j] x) = collatzAccel^[j] x := by
    have eq : collatzAccel^[j-i] (collatzAccel^[j] x) =
        collatzAccel^[j-i] (collatzAccel^[i] x) := by
      rw [← Nat.sub_add_cancel hd, Function.iterate_succ_apply, Function.iterate_succ_apply,
        he]
    rw [eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
  obtain ⟨r,hr⟩ := hx
  have repeated : collatzAccel^[(j-i)*r] (collatzAccel^[j] x) = collatzAccel^[j] x := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed loop r
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    ((Nat.le_mul_of_pos_left r hd).trans (Nat.le_add_right _ j))
  rw [← Function.iterate_add_apply, hk, Nat.add_comm r, Function.iterate_add_apply, hr,
    Function.iterate_fixed (show collatzAccel 1 = 1 by decide +kernel)] at repeated
  exact repeated.symm

theorem Stem.exclude (hx : Reaches x) (hy : 1 < y) (hz : collatzAccel z = y)
    (hu : Stem x (4*y+1)) (hs : Stem x z) : False := by
  obtain ⟨i,k,hi⟩ := hu
  obtain ⟨j,hj⟩ := hs.hit hz
  have he : collatzAccel (collatzAccel^[i] x) = collatzAccel (collatzAccel^[j] x) := by
    rw [hi, hj, Rise.sibling_next, Rise.same_next]
  have hl := Rise.up_le k (4*y+1)
  rcases lt_trichotomy i j with lt | eq | gt
  · have := later hx lt he
    omega
  · subst i
    omega
  · have := later hx gt he.symm
    omega

theorem Cut.singleton (hy : Reaches y) (hq : Q y) : Cut Q y {y} := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    rw [mem_singleton.mp hz]
    exact hq
  · intro z hz
    rw [mem_singleton.mp hz]
    exact hy
  · intro z hz x h
    rwa [mem_singleton.mp hz] at h
  intro u hu v hv _ _ _ _
  exact (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm

theorem Cut.rise (a : Cut Q (4*y+1) A) : Cut Q y A :=
  ⟨a.good,a.ends,fun _ hz _ h => (a.below hz h).rise,a.apart⟩

theorem Cut.combine (hy : 1 < y) (hz : collatzAccel z = y)
    (a : Cut Q (4*y+1) A) (b : Cut Q z B) :
    Cut Q y (A ∪ B) ∧ (A ∪ B).card = A.card+B.card := by
  have ne {u v n : ℕ} (hu : u ∈ A) (hv : v ∈ B) (hn : Reaches n)
      (hs : Stem n u) (ht : Stem n v) : False :=
    Stem.exclude hn hy hz (a.below hu hs) (b.below hv ht)
  have hd : Disjoint A B :=
    disjoint_left.mpr fun u hu hv => ne hu hv (a.ends hu) (.self u) (.self u)
  refine ⟨⟨?_,?_,?_,?_⟩,card_union_of_disjoint hd⟩
  · intro u hu
    exact (mem_union.mp hu).elim (fun h => a.good h) (fun h => b.good h)
  · intro u hu
    exact (mem_union.mp hu).elim (fun h => a.ends h) (fun h => b.ends h)
  · intro u hu n hs
    rcases mem_union.mp hu with hu | hu
    · exact (a.below hu hs).rise
    exact (b.below hu hs).side hz
  intro u hu v hv n hn hs ht
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · exact a.apart hu hv hn hs ht
  · exact (ne hu hv hn hs ht).elim
  · exact (ne hv hu hn ht hs).elim
  exact b.apart hu hv hn hs ht

/-- Each nonempty family in a cut gives at least one distinct start. -/
theorem Apart.count (ha : Apart A) (hp : ∀ ⦃z⦄, z ∈ A → 0 < (family N z).card) :
    A.card ≤ (clockBand N).card := by
  classical
  have hd : Set.PairwiseDisjoint (A : Set ℕ) (family N) := by
    intro u hu v hv ne
    refine disjoint_left.mpr fun x h k => ne ?_
    exact ha hu hv (in_band (family_subset N u h)) (mem_family.mp h).2 (mem_family.mp k).2
  have hs : A.biUnion (family N) ⊆ clockBand N := by
    intro x hx
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hx
    exact family_subset N u hu
  calc
    _ = ∑ _ ∈ A, 1 := by simp
    _ ≤ ∑ u ∈ A, (family N u).card := sum_le_sum fun _ hu => hp hu
    _ = _ := (card_biUnion hd).symm
    _ ≤ _ := card_le_card hs

#print axioms Stem.exclude
#print axioms Cut.combine
#print axioms Apart.count
end CollatzLocal.Narrow.Renew
end
