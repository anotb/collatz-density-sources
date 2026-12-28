module
public import D37GrantPackRaw
public import D37GrantJudge
public import D37GatherFast

/-! A single set of 23 binary price updates can cover many consecutive columns.
The raw values and the three lower denominators stay at matching positions. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gain.Stack
open Batch PredictJet Finset
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Profile (up ceilDiv)
set_option maxHeartbeats 4100000
set_option maxRecDepth 17000
set_option exponentiation.threshold 1000000
variable {n m : ℕ} {P Q : Prop} {r : BatchState} {u d e f : ℕ}

structure Safe (x y z w : ℕ) : Prop where
  pos : 2 ≤ x
  small : x < 2^61
  a : y < 2^33
  b : z < 2^33
  c : w < 2^33

def Paid (x y z w : ℕ) : Prop :=
  0 < y ∧ 0 < z ∧ 0 < w ∧ up (ceilDiv x y) 16 +
    up (ceilDiv x z) 16 + up (ceilDiv x w) 16 ≤ rule.peak

def Bill (n u d e f : ℕ) (P : Prop) : Prop :=
  ∃ a b c h : ℕ → ℕ, u = vec n a ∧ d = vec n b ∧ e = vec n c ∧ f = vec n h ∧
    (∀ i<n, Safe (a i) (b i) (c i) (h i)) ∧
    ((∀ i<n, Paid (a i) (b i) (c i) (h i)) → P)

theorem empty (hp : P) : Bill 0 0 0 0 0 P := by
  exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,rfl,rfl,rfl,rfl,
    fun i hi => False.elim (Nat.not_lt_zero i hi),fun _ => hp⟩

theorem use_bill (h : Bill n u d e f P)
    (test : judge n rule.peak u d e f = true) : P := by
  obtain ⟨a,b,c,t,rfl,rfl,rfl,rfl,H,L⟩ := h
  exact L (judge_eq (fun j hj => (H j hj).pos) (fun j hj => (H j hj).small)
    (fun j hj => (H j hj).a) (fun j hj => (H j hj).b) (fun j hj => (H j hj).c)
    (by decide +kernel) test)

variable {k : ℕ}

def pushAt (k h j : ℕ) := h + (j <<< (64*k))

def addVec (k : ℕ) (a b : ℕ → ℕ) (i : ℕ) := if i < k then a i else b (i-k)

theorem pushAt_vec (a b : ℕ → ℕ) :
    pushAt k (vec k a) (vec n b) = vec (k+n) (addVec k a b) := by
  have hh : 2^(64*k) = base^k := by rw [base_two,← pow_mul]
  rw [pushAt,Nat.shiftLeft_eq,hh,mul_comm (vec n b)]
  unfold vec
  rw [sum_range_add,mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [addVec,ite_eq_left (mem_range.mp hi)]
  · exact sum_congr rfl fun i _ => by
      rw [addVec,ite_eq_right (by omega : ¬k+i < k),Nat.add_sub_cancel_left,pow_add,mul_assoc]

theorem prependAt {a b c h : ℕ} (left : Bill k a b c h P) (right : Bill n u d e f Q) :
    Bill (k+n) (pushAt k a u) (pushAt k b d) (pushAt k c e) (pushAt k h f) (P ∧ Q) := by
  obtain ⟨x,y,z,t,rfl,rfl,rfl,rfl,H,L⟩ := left
  obtain ⟨x',y',z',t',rfl,rfl,rfl,rfl,H',L'⟩ := right
  refine ⟨addVec k x x',addVec k y y',addVec k z z',addVec k t t',
    pushAt_vec ..,pushAt_vec ..,pushAt_vec ..,pushAt_vec ..,?_,?_⟩
  · intro i hi
    by_cases hs : i < k
    · simpa only [addVec,ite_eq_left hs] using H i hs
    simpa only [addVec,ite_eq_right hs] using H' (i-k) (by omega)
  intro f
  constructor
  · apply L
    intro i hi
    simpa only [addVec,ite_eq_left hi] using f i (by omega)
  · apply L'
    intro i hi
    simpa only [addVec,ite_eq_right (by omega : ¬ k+i<k),Nat.add_sub_cancel_left]
      using f (k+i) (by omega)

theorem push_vec (a b : ℕ → ℕ) :
    push (vec K a) (vec n b) = vec (K+n) (addVec K a b) :=
  pushAt_vec (n:=n) (k:=K) a b

theorem prepend {a b c h : ℕ} (left : Bill K a b c h P) (right : Bill n u d e f Q) :
    Bill (K+n) (push a u) (push b d) (push c e) (push h f) (P ∧ Q) :=
  prependAt left right

theorem Bill.mono (h : Bill n u d e f P) (hp : P → Q) : Bill n u d e f Q := by
  obtain ⟨a,b,c,t,ha,hb,hc,ht,H,L⟩ := h
  exact ⟨a,b,c,t,ha,hb,hc,ht,H,hp ∘ L⟩

#print axioms use_bill
#print axioms prepend
end CollatzLocal.Frugal.Gain.Stack
end


