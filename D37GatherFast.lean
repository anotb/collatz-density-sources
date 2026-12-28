module
public import D37GatherFastRaw
public import D37FrugalPull

/-! A delta swap is a transposition of equal-width blocks. The two copies of
the masked difference are disjoint, so one multiplication distributes them. -/
@[expose] public section
namespace CollatzLocal.Frugal.Gather.Fast
open Batch Dyad
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000
set_option exponentiation.threshold 4000000

variable {t k n x y r j h i q d : ℕ}

theorem digit_xor (x y i : ℕ) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  rw [digit,digit,digit,base_two,← pow_mul,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]

theorem digit_sum (hs : ∀ j ≤ i, digit x j = 0 ∨ digit y j = 0) :
    digit (x+y) i = digit x i ^^^ digit y i := by
  have div (j : ℕ) (hj : j ≤ i) : (x+y)/base^j = x/base^j + y/base^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul]
      rcases hs j (by omega) with hx | hy
      · obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero (show x/base^j%base=0 from hx)
        rw [ha,add_comm, Nat.add_mul_div_left _ _ base_pos,Nat.mul_div_cancel_left _ base_pos, add_comm]
      · obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero (show y/base^j%base=0 from hy)
        rw [ha,Nat.add_mul_div_left _ _ base_pos,Nat.mul_div_cancel_left _ base_pos]
  have he := hs i le_rfl
  unfold digit at *
  rw [div i le_rfl, Nat.add_mod]
  rcases he with hx|hy
  · rw [hx,zero_add,Nat.mod_mod,Nat.zero_xor]
  · rw [hy,add_zero,Nat.mod_mod,Nat.xor_zero]

def cell (h : ℕ) := (base^h-1)*base^h
def pattern (d h : ℕ) := cell h * stripes (2*h) (d/2)

theorem cell_lt (h : ℕ) : cell h < base^(2*h) := by
  rw [cell,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.pow_pos base_pos) (by decide))
    (Nat.pow_pos base_pos)

theorem pattern_lt (hd : d=2 ∨ d=4) (h : ℕ) : pattern d h < base^(d*h) := by
  have he := stripes_spec (2*h) (d/2)
  rw [show 2*h*(d/2)=d*h by rcases hd with rfl|rfl <;> simp; omega] at he
  have hl := cell_lt h
  have hm := Nat.mul_le_mul_right (stripes (2*h) (d/2))
    (show cell h ≤ base^(2*h)-1 by omega)
  unfold pattern
  omega

theorem stencil_eq (hd : d=2 ∨ d=4) (hh : 0 < h) (n : ℕ) :
    stencil d h n = pattern d h * stripes (2*d*h) n := by
  have hw : 0 < 2*d*h := Nat.mul_pos (by omega) hh
  have haux (a : ℕ) : a * base^(2*h) - a * base^h = cell h * a := by
    rw [← Nat.mul_sub,cell,Nat.sub_mul,Nat.one_mul,two_mul,pow_add,mul_comm a]
  dsimp only [stencil]
  rw [bound_pow,bound_pow,stripes_formula hw, shift_eq, shift_eq, haux]
  rcases hd with rfl | rfl
  · rw [ite_eq_right (by decide : ¬2=4),pattern, show stripes (2*h) (2/2) = 1 by simp [stripes]]
    ring
  · rw [ite_eq_left rfl,shift_eq,pattern,
      show stripes (2*h) (4/2) = 1+base^(2*h) by simp [stripes]]
    ring

def active (d q : ℕ) : Prop := q<d ∧ q%2=1
instance (d q : ℕ) : Decidable (active d q) := by unfold active; infer_instance

theorem stencil_digit (hd : d=2 ∨ d=4) (hr : r<n) (hq : q<2*d) (hj : j<h) :
    digit (stencil d h n) (2*d*h*r+(q*h+j)) = if active d q then base-1 else 0 := by
  have hw : q*h+j < 2*d*h := by
    have := Nat.mul_le_mul_right h hq
    rw [Nat.succ_mul] at this
    omega
  have hp := pattern_lt hd h
  rw [stencil_eq hd (by omega), digit_stripes
    (hp.trans_le (Nat.pow_le_pow_right base_pos (Nat.mul_le_mul_right h (by omega)))) hr hw]
  by_cases ha : q<d
  · have eq : q*h+j=2*h*(q/2)+(q%2*h+j) := by
      conv => lhs; rw [← Nat.div_add_mod q 2]
      ring
    have hj' : q%2*h+j<2*h := by
      rcases (show q%2=0 ∨ q%2=1 by omega) with hm|hm <;> rw [hm] <;> omega
    rw [pattern,eq,digit_stripes (cell_lt h) (show q/2<d/2 by omega) hj', cell]
    unfold active
    rcases (show q%2=0 ∨ q%2=1 by omega) with hm|hm
    · rw [ite_eq_right (by omega),hm,zero_mul,zero_add,shift_clear _ hj]
    · rw [ite_eq_left ⟨ha,hm⟩,hm,one_mul,shift_read,low_ones hj]
  · have hl : d*h ≤ q*h+j := (Nat.mul_le_mul_right h (by omega : d≤q)).trans (Nat.le_add_right _ _)
    rw [ite_eq_right (fun hz => ha hz.1), digit,
      Nat.div_eq_of_lt (hp.trans_le (Nat.pow_le_pow_right base_pos hl)),Nat.zero_mod]

def idx (d h r q j : ℕ) := 2*d*h*r+(q*h+j)
def diff (d h n x : ℕ) := ((x >>> (64*((d-1)*h))) ^^^ x) &&& stencil d h n
def back (d q : ℕ) : Prop := d-1≤q ∧ active d (q-(d-1))
instance (d q : ℕ) : Decidable (back d q) := by unfold back; infer_instance
def perm (d q : ℕ) := if active d q then q+(d-1) else if back d q then q-(d-1) else q

theorem diff_digit (hd : d=2 ∨ d=4) (hr : r<n) (hq : q<2*d) (hj : j<h) (x : ℕ) :
    digit (diff d h n x) (idx d h r q j) =
      if active d q then digit x (idx d h r (q+(d-1)) j) ^^^ digit x (idx d h r q j) else 0 := by
  unfold idx diff
  rw [digit_mask,stencil_digit hd hr hq hj]
  split
  · rw [full_mask,digit_xor,unshift]
    congr 2
    ring
  · rw [Nat.and_zero]

theorem shift_digit (hd : d=2 ∨ d=4) (hr : r<n) (hq : q<2*d) (hj : j<h) (x : ℕ) :
    digit (diff d h n x * base^((d-1)*h)) (idx d h r q j) =
      if back d q then digit x (idx d h r q j) ^^^ digit x (idx d h r (q-(d-1)) j) else 0 := by
  unfold back
  by_cases hs : d-1≤q
  · have he : idx d h r q j = (d-1)*h + idx d h r (q-(d-1)) j := by
      unfold idx
      conv => lhs; rw [← Nat.sub_add_cancel hs]
      ring
    rw [he,shift_read,diff_digit hd hr (show q-(d-1)<2*d by omega) hj,
      Nat.sub_add_cancel hs, ← he, if_congr (and_iff_right hs) rfl rfl]
  rw [ite_eq_right (fun hz => hs hz.1)]
  cases r with
  | zero =>
    apply shift_clear
    have h' := Nat.mul_le_mul_right h (show q+1≤d-1 by omega)
    rw [Nat.succ_mul] at h'
    simp only [idx,mul_zero,zero_add]
    omega
  | succ r =>
    have he : idx d h (r+1) q j = (d-1)*h + idx d h r (d+1+q) j := by
      unfold idx
      rcases hd with rfl|rfl
      · rw [show 2-1=(1:ℕ) by rfl]; ring
      · rw [show 4-1=(3:ℕ) by rfl]; ring
    rw [he,shift_read,diff_digit hd (show r<n by omega) (show d+1+q<2*d by omega) hj,
      ite_eq_right (show ¬active d (d+1+q) by unfold active; omega)]

theorem split_lt (hh : 0<h) (hi : i<h*n) :
    ∃ a b : ℕ, a<n ∧ b<h ∧ i=h*a+b :=
  ⟨i/h,i%h,(Nat.div_lt_iff_lt_mul hh).mpr (by rw [mul_comm];exact hi),
    Nat.mod_lt _ hh,(Nat.div_add_mod _ _).symm⟩

theorem idx_lt (hr : r<n) (hq : q<2*d) (hj : j<h) : idx d h r q j < 2*d*h*n := by
  have h₁ := Nat.mul_le_mul_right h hq
  have h₂ := Nat.mul_le_mul_left (2*d*h) hr
  rw [Nat.succ_mul] at h₁
  rw [Nat.mul_succ] at h₂
  unfold idx
  omega

theorem swap_digit (hd : d=2 ∨ d=4) (hr : r<n) (hq : q<2*d) (hj : j<h) (x : ℕ) :
    digit (mulSwap d h n x) (idx d h r q j) = digit x (idx d h r (perm d q) j) := by
  have he : mulSwap d h n x = x ^^^ (diff d h n x * base^((d-1)*h) + diff d h n x) := by
    dsimp only [mulSwap,diff]
    rw [shift_eq,one_mul,Nat.mul_add,mul_one]
  have hs (z : ℕ) (hz : z ≤ idx d h r q j) :
      digit (diff d h n x * base^((d-1)*h)) z = 0 ∨ digit (diff d h n x) z = 0 := by
    obtain ⟨r',a,hr',ha,rfl⟩ := split_lt (Nat.mul_pos (by omega) (by omega))
      (hz.trans_lt (idx_lt hr hq hj))
    rw [mul_comm] at ha
    obtain ⟨q',j',hq',hj',rfl⟩ := split_lt (by omega) ha
    rw [mul_comm h q']
    change digit _ (idx d h r' q' j') = 0 ∨ digit _ (idx d h r' q' j') = 0
    rw [shift_digit hd hr' hq' hj', diff_digit hd hr' hq' hj']
    by_cases hq'' : active d q'
    · left
      rw [ite_eq_right (show ¬back d q' by unfold back;unfold active at *;omega)]
    · right
      rw [ite_eq_right hq'']
  rw [he,digit_xor,digit_sum hs,shift_digit hd hr hq hj,diff_digit hd hr hq hj,perm]
  by_cases ha : active d q
  · have hn : ¬back d q := by unfold back;unfold active at *; omega
    rw [ite_eq_left ha,ite_eq_left ha,ite_eq_right hn,Nat.zero_xor,Nat.xor_comm (digit x (idx d h r (q+(d-1)) j)),
      ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · rw [ite_eq_right ha,ite_eq_right ha,Nat.xor_zero]
    split
    · rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · rw [Nat.xor_zero]

variable {u v : ℕ}

theorem deuce_digit (hk : k≤12) (hr : r<2^(12-k)) (hu : u<2) (hj : j<2^k) (x : ℕ) :
    digit (deuce k x) ((2*r+u)*2^k+j) = digit x (2*(2^k*r+j)+u) := by
  induction k generalizing r j with
  | zero =>
    rw [pow_zero] at hj
    rw [deuce,pow_zero,show j=0 by omega,mul_one,one_mul,add_zero,add_zero]
  | succ k ih =>
    rw [show 12-(k+1)=11-k by omega] at hr
    rw [pow_succ] at hj
    obtain ⟨v,i,hv,hi,rfl⟩ := split_lt (Nat.pow_pos (by decide)) hj
    have hp : perm 2 (2*u+v)=2*v+u :=
      (by decide : ∀ a b : Fin 2, perm 2 (2*a.val+b.val)=2*b.val+a.val) ⟨u,hu⟩ ⟨v,hv⟩
    have hre : 2*r+v < 2^(12-k) := by
      rw [show 12-k=11-k+1 by omega,pow_succ]
      omega
    rw [deuce,pow_succ,show (2*r+u)*(2^k*2)+(2^k*v+i)=idx 2 (2^k) r (2*u+v) i by
      unfold idx;ring,swap_digit (Or.inl rfl) hr (show 2*u+v<2*2 by omega) hi,hp,
      show idx 2 (2^k) r (2*v+u) i = (2*(2*r+v)+u)*2^k+i by unfold idx;ring,
      ih (by omega) hre hi]
    congr 1
    ring

def halfPerm (q : ℕ) := 2*perm 4 (q/2)+q%2

theorem swapor (hr : r<n) (hq : q<16) (hj : j<h) (x : ℕ) :
    digit (mulSwap 4 (2*h) n x) ((16*r+q)*h+j) =
      digit x ((16*r+halfPerm q)*h+j) := by
  have hj' : q%2*h+j<2*h := by
    rcases (show q%2=0 ∨ q%2=1 by omega) with hm|hm <;> rw [hm] <;> omega
  have he : (16*r+q)*h+j=idx 4 (2*h) r (q/2) (q%2*h+j) := by
    unfold idx
    conv => lhs; rw [← Nat.div_add_mod q 2]
    ring
  rw [he,swap_digit (Or.inr rfl) hr (show q/2<2*4 by omega) hj']
  unfold idx halfPerm
  congr 1
  ring

theorem swapev (hr : r<n) (hq : q<16) (hj : j<h) (x : ℕ) :
    digit (mulSwap 4 h (n*2) x) ((16*r+q)*h+j) =
      digit x ((16*r+(8*(q/8)+perm 4 (q%8)))*h+j) := by
  have he : (16*r+q)*h+j=idx 4 h (2*r+q/8) (q%8) j := by
    unfold idx
    conv => lhs; rw [← Nat.div_add_mod q 8]
    ring
  rw [he,swap_digit (Or.inr rfl) (show 2*r+q/8<n*2 by omega) (show q%8<2*4 by omega) hj]
  unfold idx
  congr 1
  ring

theorem quad_digit (hk : k≤5) (hr : r<2^(11-2*k)) (hu : u<4) (hj : j<4^k) (x : ℕ) :
    digit (mulQuad k x) ((4*r+u)*4^k+j) = digit x (4*(4^k*r+j)+u) := by
  induction k generalizing r j with
  | zero =>
    rw [pow_zero] at hj
    rw [mulQuad,pow_zero,show j=0 by omega,mul_one,one_mul,add_zero,add_zero]
  | succ k ih =>
    rw [show 11-2*(k+1)=9-2*k by omega] at hr
    rw [pow_succ] at hj
    obtain ⟨v,i,hv,hi,rfl⟩ := split_lt (Nat.pow_pos (by decide)) hj
    have hp : halfPerm (4*u+v)<16 ∧
        8*(halfPerm (4*u+v)/8)+perm 4 (halfPerm (4*u+v)%8)=4*v+u :=
      (by decide +kernel : ∀ a b : Fin 4, halfPerm (4*a.val+b.val)<16 ∧
        8*(halfPerm (4*a.val+b.val)/8)+perm 4 (halfPerm (4*a.val+b.val)%8)=4*b.val+a.val)
        ⟨u,hu⟩ ⟨v,hv⟩
    have hre : 4*r+v < 2^(11-2*k) := by
      rw [show 11-2*k=9-2*k+2 by omega,pow_add]
      omega
    rw [mulQuad,pow_succ,show (4*r+u)*(4^k*4)+(4^k*v+i)=(16*r+(4*u+v))*4^k+i by ring,
      swapor hr (show 4*u+v<16 by omega) hi,show 10-2*k=9-2*k+1 by omega,pow_succ,
      swapev hr hp.1 hi,hp.2,show (16*r+(4*v+u))*4^k+i=(4*(4*r+v)+u)*4^k+i by ring,
      ih (by omega) hre hi]
    congr 1
    ring

/-! Joining the short tails of each residue class in output order. -/

theorem snip_eq (h x : ℕ) : snip h x = x % base^h := by
  have hb : bound h = 2^(64*h) := by rw [bound_pow,base_two,← pow_mul]
  rw [snip,hb,Nat.and_two_pow_sub_one_eq_mod,← hb,bound_pow]

theorem snip_lt (h x : ℕ) : snip h x < base^h := by
  rw [snip_eq]
  exact Nat.mod_lt _ (Nat.pow_pos base_pos)

theorem snip_digit (x : ℕ) (hi : i<h) : digit (snip h x) i = digit x i := by
  rw [snip_eq,digit_clip _ hi]

def Run (t x a n y : ℕ) := y < base^n ∧ ∀ i<n, digit y i=digit x ((t*(a+i))%N)

theorem run_end {a : ℕ} (hy : ∀ i<h, digit y i=digit x ((t*(a+i))%N)) :
    Run t x a h (snip h y) := by
  refine ⟨snip_lt _ _, fun i hi => ?_⟩
  rw [snip_digit _ hi,hy _ hi]

theorem run_join {a z : ℕ} (hy : ∀ i<h, digit y i=digit x ((t*(a+i))%N))
    (hz : Run t x (a+h) n z) : Run t x a (h+n) (join h y z) := by
  rw [join,shift_eq,mul_comm z]
  refine ⟨?_,fun i hi => ?_⟩
  · rw [pow_add]
    calc
      _ < base^h + base^h*z := Nat.add_lt_add_right (snip_lt h y) _
      _ = base^h*(z+1) := by rw [Nat.mul_succ,add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hz.1
  · by_cases hh : i<h
    · rw [low_part (snip_lt _ _) hh,snip_digit _ hh,hy _ hh]
    · obtain ⟨j,hj,rfl⟩ : ∃ j, j<n ∧ i=h+j := ⟨i-h,by omega,by omega⟩
      rw [high_part (snip_lt _ _),hz.2 _ hj,add_assoc]

theorem byFour_run (x : ℕ) : Run 4 x 0 N (byFour x) := by
  have hq (r u j : ℕ) (hr : r<2) (hu : u<4) (hj : j<1024) :
      digit (mulQuad 5 x) ((4*r+u)*1024+j)=digit x (4*(1024*r+j)+u) :=
    quad_digit (k:=5) (by decide) hr hu hj x
  unfold byFour merge
  refine run_join (a:=0) (n:=5537) ?_ ?_
  · intro i hi
    have h0 := hq 0 0 i (by decide) (by decide) hi
    simp only [Nat.mul_zero,zero_add,Nat.zero_mul,add_zero] at h0
    rw [h0]
    unfold N
    congr 1
    omega
  refine run_join (a:=1024) (n:=4920) ?_ ?_
  · intro i hi
    rw [dropL,unshift,hq 1 0 i (by decide) (by decide) (by omega)]
    unfold N
    congr 1
    omega
  refine run_join (a:=1641) (n:=3896) ?_ ?_
  · intro i hi
    rw [dropL,unshift,hq 0 3 i (by decide) (by decide) (by omega)]
    unfold N
    congr 1
    omega
  refine run_join (a:=2665) (n:=3280) ?_ ?_
  · intro i hi
    rw [dropL,unshift,hq 1 3 i (by decide) (by decide) (by omega)]
    unfold N
    congr 1
    omega
  refine run_join (a:=3281) (n:=2256) ?_ ?_
  · intro i hi
    rw [dropL,unshift,hq 0 2 i (by decide) (by decide) (by omega)]
    unfold N
    congr 1
    omega
  refine run_join (a:=4305) (n:=1640) ?_ ?_
  · intro i hi
    rw [dropL,unshift,hq 1 2 i (by decide) (by decide) (by omega)]
    unfold N
    congr 1
    omega
  refine run_join (a:=4921) (n:=616) ?_ ?_
  · intro i hi
    rw [dropL,unshift,hq 0 1 i (by decide) (by decide) (by omega)]
    unfold N
    congr 1
    omega
  refine run_end (a:=5945) ?_
  · intro i hi
    rw [dropL,unshift,hq 1 1 i (by decide) (by decide) (by omega)]
    unfold N
    congr 1
    omega

theorem byTwo_run (x : ℕ) : Run 2 x 0 N (byTwo x) := by
  have hq (u j : ℕ) (hu : u<2) (hj : j<4096) :
      digit (deuce 12 x) (u*4096+j)=digit x (2*j+u) := by
    have he := deuce_digit (k:=12) (r:=0) (by decide) (by decide) hu hj x
    simpa only [Nat.mul_zero,zero_add,show 2^12=(4096:ℕ) by rfl] using he
  dsimp only [byTwo]
  refine run_join (a:=0) (n:=3280) ?_ ?_
  · intro i hi
    have h0 := hq 0 i (by decide) (by omega)
    simp only [zero_add,Nat.zero_mul,add_zero] at h0
    rw [h0]
    unfold N
    congr 1
    omega
  refine run_end (a:=3281) ?_
  intro i hi
  rw [dropL,unshift,hq 1 i (by decide) (by omega)]
  unfold N
  congr 1
  omega
theorem triple_digit (x : ℕ) (hi : i<K) : digit (triple x) i = digit x (3*i) := by
  rw [triple,snip_digit _ hi]
  have he := collect_spec (t:=3) (k:=12) (r:=0) (by decide) (by decide) (by decide)
    (hi.trans_le (by decide)) x
  simpa only [Nat.mul_zero,zero_add] using he

theorem byThree_run (x : ℕ) : Run 3 x 0 N (byThree x) := by
  have he : byThree x = triple x * stripes K 3 := by
    simp only [byThree,shift_eq,stripes]
    ring
  have hl : triple x < base^K := snip_lt _ _
  rw [he]
  refine ⟨?_,fun i hi => ?_⟩
  · have hm := Nat.mul_le_mul_right (stripes K 3) (show triple x ≤ base^K-1 by omega)
    rw [show N=K*3 by rfl,← stripes_spec]
    exact Nat.lt_succ_of_le hm
  · have hmod : i%K<K := Nat.mod_lt _ (by decide)
    have hr : i/K<3 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hi
    have hd := digit_stripes hl hr hmod
    rw [Nat.div_add_mod] at hd
    rw [hd,triple_digit x hmod,zero_add,show N=3*K by rfl,Nat.mul_mod_mul_left]

theorem rotate_lt (c : ℕ) (hx : x<base^N) : rotate c x<base^N := by
  dsimp only [rotate]
  split
  · exact hx
  · exact snip_lt _ _

theorem rotate_digit (c : ℕ) (hx : x<base^N) (hi : i<N) :
    digit (rotate c x) i = digit x ((i+c)%N) := by
  dsimp only [rotate]
  rw [← Nat.add_mod_mod i c N]
  split
  next hr =>
    rw [hr,add_zero,Nat.mod_eq_of_lt hi]
  next =>
    rw [snip_digit _ hi,dropL,unshift,add_comm (c%N)]
    have he : x+(x <<< (64*N))=x*stripes N 2 := by
      simp only [shift_eq,stripes]
      ring
    rw [he]
    have hr : (i+c%N)/N<2 := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      have := Nat.mod_lt c (by decide : 0<N)
      omega
    have hd := digit_stripes hx hr (Nat.mod_lt (i+c%N) (by decide : 0<N))
    rw [Nat.div_add_mod] at hd
    exact hd

theorem pull_run (hx : x<base^N) (ht : 0<t) (hu : t≤4) (c : ℕ) :
    Run t (rotate c x) 0 N (pull t c x) := by
  rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl
  · refine ⟨rotate_lt c hx,fun i hi => ?_⟩
    rw [zero_add,one_mul,Nat.mod_eq_of_lt hi]
    rfl
  · exact byTwo_run _
  · exact byThree_run _
  · exact byFour_run _

theorem pull_spec (hx : x < base^N) (ht : 0 < t) (hu : t ≤ 4) (c : ℕ) :
    pull t c x = vec N (fun i => digit x ((t*i+c)%N)) := by
  have hr := pull_run hx ht hu c
  refine digits_eq hr.1 fun i hi => ?_
  rw [hr.2 i hi,zero_add,rotate_digit c hx (Nat.mod_lt _ (by decide)),Nat.mod_add_mod]

theorem pull_vec {v : ℕ → ℕ} (hv : Fits N v) (ht : 0 < t) (hu : t ≤ 4) (c : ℕ) :
    pull t c (vec N v) = vec N (fun i => v ((t*i+c)%N)) := by
  rw [pull_spec (vec_lt hv) ht hu c]
  exact vec_congr fun _ _ => digit_vec hv (Nat.mod_lt _ (by decide))

theorem pullK_vec {v : ℕ → ℕ} (hv : Fits N v) (c : ℕ) :
    pullK c (vec N v) = vec K (fun i => v ((3*i+c)%N)) := by
  unfold pullK
  refine digits_eq (show triple (rotate c (vec N v))<base^K from snip_lt _ _) fun i hi => ?_
  have h : 3*i<N := by unfold K at hi;unfold N;omega
  rw [triple_digit _ hi,rotate_digit c (vec_lt hv) h,digit_vec hv (Nat.mod_lt _ (by decide))]

theorem pull_eq (hx : x < base^N) (ht : 0 < t) (hu : t ≤ 4) (c : ℕ) :
    pull t c x = Frugal.pull t c x := by
  rw [pull_spec hx ht hu c,Frugal.pull_spec hx ht hu c]

#print axioms pull_vec
#print axioms pullK_vec
#print axioms pull_eq
end CollatzLocal.Frugal.Gather.Fast
end
