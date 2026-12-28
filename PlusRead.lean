module

public import Level.Five.GateNarrowTreeGather
public import PlusFloor

/-!
# Reading a main row and its ternary projection

For each input z the auxiliary array l(z) is certified at most w(z).
Its period is one third as long. After dividing by three, the checked
inequality therefore remains valid for every lift of the missing trit.
No property of the algorithm that chose those auxiliary values is used.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus
open CollatzLocal.Batch Pack

variable {m e n r k c i h j a b d : ℕ} {w v l q : ℕ → ℕ}

def dual (a b d : ℕ) (w v l q : ℕ → ℕ) (i : ℕ) : Prop :=
  l (3*i+0) ≤ w (3*i+0) ∧
  l (3*i+1) ≤ w (3*i+1) ∧
  l (3*i+2) ≤ w (3*i+2) ∧
  268435456 * w (3*i+0) ≤ a * v (12*i+1) ∧
  268435456 * w (3*i+1) ≤ a * v (12*i+5) + b * l (4*i+1) ∧
  268435456 * w (3*i+2) ≤ a * v (12*i+9) + d * q (2*i+1)

private theorem direct (hh : h < r) (p : ℕ → ℕ) :
    clean n (p h) = vec n (fun j => value n r p (h+r*j)) := by
  have cl : clean n (p h) < base ^ n := by
    refine (Nat.and_le_right ..).trans_lt ?_
    rw [copies]
    exact vec_lt (const_fits (by decide : 134217727 < base))
  refine digits_eq cl ?_
  intro j hj
  rw [value,Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < r),
    Nat.div_eq_of_lt hh, zero_add, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hh]

private theorem parent (hh : h < r) {z : ℕ} (hz : z ≤ 2) (p : ℕ → ℕ) :
    clean n (p (3*h+z)) = vec n (fun j => value n (3*r) p (3*(h+r*j)+z)) := by
  rw [direct (by omega : 3*h+z < 3*r)]
  congr 1
  funext j
  congr 1
  ring

private theorem above (hn : 6 ≤ n) (hk : n ≤ 2^k) (hh : h < r)
    {z : ℕ} (hz : z ≤ 2) (p : ℕ → ℕ) :
    pick n (3*r) k p (3*h+z) 4 1 =
      vec n (fun j => value n (3*r) p (12*(h+r*j)+(4*z+1))) := by
  rw [read_pick hn hk (by omega : 3*h+z < 3*r) (by decide) (by decide) (by decide)]
  congr 1
  funext j
  congr 1
  ring

theorem row_test (hn : 6 ≤ n) (hk : n ≤ 2^k) (hh : h < r)
    (hs : a ≤ 536870912 ∧ b ≤ 536870912 ∧ d ≤ 536870912)
    (ha : test n r k a b d w v l q h = true) (hj : j < n) :
    dual a b d (value n (3*r) w) (value n (3*r) v)
      (value n r l) (value n r q) (h + r*j) := by
  have hv (p : ℕ → ℕ) (s x y z : ℕ) := value_le (show 0 < n by omega) s p (x*(h+r*z)+y)
  have hd (x y : ℕ) (h₁ : 2 ≤ x) (h₂ : x ≤ 12) (h₃ : y ≤ 10) :=
    read_pick hn hk hh h₁ h₂ h₃
  simp only [test, Bool.and_eq_true, and_assoc,
    parent hh (by decide : 0 ≤ 2), parent hh (by decide : 1 ≤ 2), parent hh (le_refl 2),
    above hn hk hh (by decide : 0 ≤ 2), above hn hk hh (by decide : 1 ≤ 2),
    above hn hk hh (le_refl 2),
    hd 3 0 (by decide) (by decide) (by decide),
    hd 3 1 (by decide) (by decide) (by decide),
    hd 3 2 (by decide) (by decide) (by decide),
    hd 4 1 (by decide) (by decide) (by decide),
    hd 2 1 (by decide) (by decide) (by decide), vec_mul, vec_sum] at ha
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := ha
  have small (p : ℕ → ℕ) (s y i : ℕ) (_ : i < n) :
      value n s p (3*(h+r*i)+y) < high := (hv p s 3 y i).trans_lt (by decide)
  have left (y i : ℕ) (_ : i<n) :
      268435456 * value n (3*r) w (3*(h+r*i)+y) < high :=
    (Nat.mul_le_mul_left _ (hv w (3*r) 3 y i)).trans_lt (by decide)
  have right (y i : ℕ) := Nat.mul_le_mul hs.1 (hv v (3*r) 12 y i)
  refine ⟨compare_ok (small l r 0) (small w (3*r) 0) h₀ j hj,
    compare_ok (small l r 1) (small w (3*r) 1) h₁ j hj,
    compare_ok (small l r 2) (small w (3*r) 2) h₂ j hj,
    compare_ok (left 0) ?_ h₃ j hj, compare_ok (left 1) ?_ h₄ j hj,
    compare_ok (left 2) ?_ h₅ j hj⟩
  · exact fun i _ => (right 1 i).trans_lt (by decide)
  · exact fun i _ => (Nat.add_le_add (right 5 i)
      (Nat.mul_le_mul hs.2.1 (hv l r 4 1 i))).trans_lt (by decide)
  · exact fun i _ => (Nat.add_le_add (right 9 i)
      (Nat.mul_le_mul hs.2.2 (hv q r 2 1 i))).trans_lt (by decide)

theorem lifted (hn : 6 ≤ n) (hk : n ≤ 2^k) (hr : 0 < r)
    (hs : a ≤ 536870912 ∧ b ≤ 536870912 ∧ d ≤ 536870912)
    (cov : ∀ h < r, test n r k a b d w v l q h = true) (z : ℕ) :
    dual a b d (value n (3*r) w) (value n (3*r) v) (value n r l) (value n r q) z := by
  have hh := Nat.mod_lt (z % (r*n)) hr
  have hj : (z % (r*n)) / r < n := (Nat.div_lt_iff_lt_mul hr).mpr
    (by rw [mul_comm n r]; exact Nat.mod_lt _ (by positivity))
  have hw := row_test hn hk hh hs (cov _ hh) hj
  rw [Nat.mod_add_div] at hw
  have pull (p : ℕ → ℕ) (x y : ℕ) :
      value n r p (x*(z%(r*n))+y) = value n r p (x*z+y) := by
    rw [← value_mod n r p (x*(z%(r*n))+y), ← value_mod n r p (x*z+y)]
    exact congrArg (value n r p) (((Nat.mod_modEq z (r*n)).mul_left x).add_right y)
  have full (p : ℕ → ℕ) (x y : ℕ) :
      value n (3*r) p (3*x*(z%(r*n))+y) = value n (3*r) p (3*x*z+y) := by
    have he : 3*x*z+y = 3*x*(z%(r*n))+y + (3*r*n)*(x*(z/(r*n))) := by
      calc
        _ = 3*x*(z%(r*n)+r*n*(z/(r*n)))+y := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [he, ← value_mod n (3*r) p (_ + (3*r*n)*_), Nat.add_mul_mod_self_left, value_mod]
  have p3 (y : ℕ) : value n (3*r) w (3*(z%(r*n))+y) = value n (3*r) w (3*z+y) :=
    full w 1 y
  have p12 (y : ℕ) : value n (3*r) v (12*(z%(r*n))+y) = value n (3*r) v (12*z+y) :=
    full v 4 y
  simpa only [dual,p3,p12,pull] using hw

theorem floor_of_cover {L : ℕ} {s : ℕ → ℕ} (hn : 0 < n) (hr : 0 < r)
    (small : L < high) (hc : Cover (aboveFloor n L s) 0 r) (z : ℕ) :
    L ≤ value n r s z := by
  have hh := Nat.mod_lt z hr
  have ht := hc.span.all _ hh
  rw [aboveFloor,copies,direct hh] at ht
  have bound (i : ℕ) (_ : i < n) : value n r s (z%r + r*i) < high :=
    (value_le hn r s _).trans_lt (by decide)
  have h := compare_ok (fun _ _ => small) bound ht _ (Nat.mod_lt (z/r) hn)
  have he : value n r s (z%r + r*(z/r%n)) = value n r s z := by
    rw [value,value,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hr,
      Nat.div_eq_of_lt hh,zero_add,Nat.mod_mod,Nat.mod_mod]
  exact h.trans_eq he

theorem from_grid {p : Prices m e} {f L : ℕ} {u s : ℕ → ℕ → ℕ}
    (hn : 6 ≤ n) (hk : n ≤ 2^k) (hr : 6 ≤ r)
    (ht : 134217727 ≤ f * digit (clean n (u 1 5)) 0)
    (small : L < high) (floor : Cover (aboveFloor n L (s 0)) 0 r)
    (cov : ∀ c ≤ 13, ∀ h < r,
      test n r k p.a (if c = 0 then 0 else p.b) (if c = 0 then 0 else p.d)
        (u c) (u (min 13 (c+2))) (s c) (s (c-1)) h = true) :
    Support p f L 134217727 := by
  have hp : 0 < r := by omega
  have ht' : 134217727 ≤ f * value n (3*r) (u 1) 5 := by
    rw [value,Nat.mod_eq_of_lt (by omega : 5<3*r),Nat.div_eq_of_lt (by omega : 5<3*r),
      Nat.zero_mod]
    exact ht
  have pos : 0 < value n (3*r) (u 1) 5 := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ht'
    omega
  have rows (c : ℕ) (hc : c ≤ 13) (z : ℕ) :=
    lifted hn hk hp (by have := p.small; split <;> omega) (cov c hc) z
  have side (c z : ℕ) (hc : c ≤ 13) : value n r (s c) z ≤ value n (3*r) (u c) z := by
    obtain ⟨h₀,h₁,h₂,_⟩ := rows c hc (z/3)
    rcases show z%3 = 0 ∨ z%3 = 1 ∨ z%3 = 2 by omega with h | h | h
    · rwa [show 3*(z/3)+0 = z by omega] at h₀
    · rwa [show 3*(z/3)+1 = z by omega] at h₁
    · rwa [show 3*(z/3)+2 = z by omega] at h₂
  refine ⟨fun c => value n (3*r) (u c), ⟨pos, fun c z _ =>
    (value_le (by omega) (3*r) (u c) z).trans ht', ?_⟩,
    fun z => (floor_of_cover (by omega) hp small floor z).trans (side 0 z (by decide)),
    fun c z _ => value_le (by omega) (3*r) (u c) z⟩
  intro c z hc
  obtain ⟨_,_,_,h₀,h₁,h₂⟩ := rows c hc z
  refine ⟨h₀,h₁.trans (Nat.add_le_add_left ?_ _),h₂.trans (Nat.add_le_add_left ?_ _)⟩
  · split
    · rw [zero_mul]
    exact Nat.mul_le_mul_left _ (side _ _ hc)
  · split
    · rw [zero_mul]
    exact Nat.mul_le_mul_left _ (side (c-1) _ (by omega))

#print axioms row_test
#print axioms lifted
#print axioms floor_of_cover
#print axioms from_grid
end CollatzLocal.Narrow.RangePlus
end
