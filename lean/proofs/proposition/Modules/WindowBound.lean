import GapRecurrence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}

def err (b : Nat → Nat) (k n : Nat) : ℤ := (n:ℤ) - gap b n - gap b (n+k)
def area (b : Nat → Nat) (k : Nat) : Nat → ℤ
  | 0 => 0
  | n+1 => area b k n + err b k n

def cost (b : Nat → Nat) (k j t : Nat) : ℤ :=
  (t:ℤ) * ((j:ℤ) - k - t) + area b k t

lemma cost_step (j t : Nat) : cost b k j (t+1) = cost b k j t +
    ((j:ℤ) - k - 1 - t - gap b t - gap b (t+k)) := by
  simp only [cost,area,err,Nat.cast_add,Nat.cast_one]
  ring

lemma peak (h : KimberlingMosesUnitSolution k a b) (j t : Nat) :
    cost b k j t ≤ cost b k j (gap b j) := by
  rcases le_total t (gap b j) with l|l
  · suffices ∀ s, t ≤ s → s ≤ gap b j → cost b k j t ≤ cost b k j s from this _ l le_rfl
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ s _ ih =>
      intro r
      rw [cost_step]
      have := (h.inverse j s).mp r
      have := ih (by omega)
      omega
  · induction t,l using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      rw [cost_step]
      have := h.inverse j t
      omega

def dual (b : Nat → Nat) (k j : Nat) := cost b k j (gap b j)

lemma dual_step (h : KimberlingMosesUnitSolution k a b) (j : Nat) :
    dual b k (j+1) = dual b k j + gap b j := by
  unfold dual
  have e : cost b k (j+1) (gap b j) = cost b k j (gap b j) + gap b j := by
    simp only [cost,Nat.cast_add,Nat.cast_one]; ring
  have l := h.lowerB j
  have r := h.lowerB (j+1)
  have s := h.stepB j
  rcases (show gap b (j+1) = gap b j ∨ gap b (j+1) = gap b j + 1 by omega) with p|p
  · rw [p,e]
  · rw [p,cost_step,e]
    have := h.inverse j (gap b j)
    have := h.inverse (j+1) (gap b j)
    omega

lemma early (h : KimberlingMosesUnitSolution k a b) (j : Nat) (hj : j ≤ k) : gap b j = 0 := by
  have := h.inverse j 0
  omega

lemma balance (h : KimberlingMosesUnitSolution k a b) (n : Nat) :
    2 * (area b k n + dual b k n + dual b k (n+k)) = (n:ℤ)*((n:ℤ)-1) := by
  induction n with
  | zero =>
    simp [dual,h.early 0 (by omega),h.early k le_rfl,cost,area]
  | succ n ih =>
    rw [show n.succ+k = n+k+1 by omega,area,h.dual_step,h.dual_step]
    simp only [err,Nat.cast_succ]
    linarith

def window (b : Nat → Nat) (k n : Nat) := area b k (n+k) - area b k n
lemma cancel (h : KimberlingMosesUnitSolution k a b) (n t : Nat) :
    2*(window b k n + window b k t) - (k:ℤ)*((k:ℤ)-1) =
      2*((dual b k n - cost b k n t) -
      (dual b k (n+k+k) - cost b k (n+k+k) (t+k))) := by
  have e := h.balance (n+k)
  have f := h.balance n
  unfold window cost
  simp only [Nat.cast_add] at *
  linarith
end KimberlingMosesUnitSolution

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}

lemma start_bounds (h : KimberlingMosesUnitSolution k a b) (n : Nat) (hn : n ≤ k) :
    n ≤ 2 * gap b (n+k) ∧ 8 * gap b (n+k) ≤ 5*n+4 := by
  have aux (i : Nat) (hi : i ≤ k) : gap b (i+k) ≤ i ∧ i ≤ 2*gap b (i+k) := by
    have l := h.inverse (i+k) i
    have r := h.inverse (i+k) (gap b (i+k))
    have e := h.early (gap b (i+k)) (by omega)
    have v := h.inverse (gap b (i+k)+k) (gap b (i+k))
    omega
  have up (i : Nat) (hi : i ≤ k) : 3*gap b (i+k) ≤ 2*i+1 := by
    have := aux i hi
    have := aux (gap b (i+k)-1) (by omega)
    have := h.inverse (i+k) (gap b (i+k)-1)
    omega
  have low (i : Nat) (hi : i ≤ k) : 3*i ≤ 5*gap b (i+k)+1 := by
    have := aux i hi
    have := up (gap b (i+k)) (by omega)
    have := h.early (gap b (i+k)) (by omega)
    have := h.inverse (i+k) (gap b (i+k))
    omega
  have := aux n hn
  have := low (gap b (n+k)-1) (by omega)
  have := h.inverse (n+k) (gap b (n+k)-1)
  omega

lemma initial_area (h : KimberlingMosesUnitSolution k a b) (n : Nat) (hn : n ≤ k) :
    3*(n:ℤ)^2-11*n ≤ 16*area b k n ∧ 16*area b k n ≤ 4*(n:ℤ)^2-4*n := by
  induction n with
  | zero => simp [area]
  | succ n ih =>
    have l : n ≤ k := by omega
    obtain ⟨u,v⟩ := h.start_bounds n l
    obtain ⟨f,g⟩ := ih l
    have lo : 3*(n:ℤ)-4 ≤ 8*err b k n := by unfold err;rw [h.early n l];omega
    have hi : 2*err b k n ≤ (n:ℤ) := by unfold err;omega
    rw [area,Nat.cast_succ]
    constructor <;> linarith

lemma incr (n : Nat) : window b k (n+1) = window b k n + k + gap b n - gap b (n+k+k) := by
  unfold window
  rw [show n+1+k=n+k+1 by omega,area,area]
  unfold err;omega

lemma enclosure (h : KimberlingMosesUnitSolution k a b) (hk : 1 ≤ k) (n : Nat) :
    3*(k:ℤ)^2-11*k ≤ 16*window b k n ∧ 16*window b k n ≤ 5*(k:ℤ)^2+3*k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      have e := h.initial_area k le_rfl
      rw [window,Nat.zero_add,area]
      constructor <;> nlinarith
    have upper : 16*window b k n ≤ 5*(k:ℤ)^2+3*k := by
      have t := h.inverse n (n-1)
      have lo := (ih (gap b n) (by omega)).1
      have e := h.cancel n (gap b n)
      have p := h.peak (n+k+k) (gap b n+k)
      unfold dual at e
      linarith
    refine ⟨?_,upper⟩
    by_cases low : gap b (n+k+k) < k
    · have hx := (ih (n-1) (by omega)).1
      have e := incr (b:=b) (k:=k) (n-1)
      rw [show n-1+1=n by omega] at e
      have := h.lowerB (n-1+k+k)
      have := h.lowerB (n+k+k)
      have := h.b_increasing.monotone (show n-1+k+k ≤ n+k+k by omega)
      omega
    let t := gap b (n+k+k)-k
    have eq : t+k=gap b (n+k+k) := by unfold t;omega
    have lt : t ≤ n := by have := h.inverse (n+k+k) (n+k);omega
    have hi : 16*window b k t ≤ 5*(k:ℤ)^2+3*k := by
      rcases lt.eq_or_lt with e|l
      · rwa [e]
      exact (ih t l).2
    have e := h.cancel n t
    rw [eq] at e
    have p := h.peak n t
    unfold dual at e
    linarith
end KimberlingMosesUnitSolution

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}

lemma smooth (h : KimberlingMosesUnitSolution k a b) (i : Nat) :
    err b k i - 1 ≤ err b k (i+1) ∧ err b k (i+1) ≤ err b k i + 1 := by
  have aux (j : Nat) : gap b j ≤ gap b (j+1) ∧ gap b (j+1) ≤ gap b j + 1 := by
    have := h.lowerB j
    have := h.lowerB (j+1)
    have := h.stepB j
    omega
  have := aux i
  have := aux (i+k)
  unfold err
  rw [show i+1+k=i+k+1 by omega]
  omega

lemma cone (h : KimberlingMosesUnitSolution k a b) (i n : Nat) :
    err b k i - n ≤ err b k (i+n) ∧
    (n:ℤ)*(2*err b k i - n + 1) ≤ 2*(area b k (i+n)-area b k i) ∧
    (n:ℤ)*(2*err b k (i+n) - n - 1) ≤ 2*(area b k (i+n)-area b k i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨s,t⟩ := h.smooth (i+n)
    obtain ⟨u,v,w⟩ := ih
    have z := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg n)
    have recu : area b k (i+n+1) = area b k (i+n)+err b k (i+n) := rfl
    rw [show i+n.succ=i+n+1 by omega,recu,Nat.cast_succ]
    refine ⟨by omega,?_,?_⟩ <;> linarith

lemma tent (h : KimberlingMosesUnitSolution k a b) (i r : Nat) (e : k = 4*r)
    (p : err b k i = 2*(r:ℤ)) (q : err b k (i+2*r) = 2*(r:ℤ)) :
    5*(k:ℤ)^2+4*k ≤ 16*window b k i := by
  have x := (h.cone i r).2.1
  have y := (h.cone (i+r) r).2.2
  have z := (h.cone (i+2*r) (2*r)).2.1
  rw [show i+r+r=i+2*r by omega,q] at y
  rw [show i+2*r+2*r=i+k by omega,q,Nat.cast_mul,Nat.cast_ofNat] at z
  rw [p] at x
  unfold window
  subst k
  push_cast
  linarith
end KimberlingMosesUnitSolution

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}

theorem four_all (h : KimberlingMosesUnitSolution k a b) (hk : 1 ≤ k) (r : Nat) (e : k = 4*r)
    (j : Nat) : gap b j + gap b (j+k) ≤ j ∧ j ≤ gap b j + gap b (j+k) + k/2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨l,u⟩ := h.lowerGap j (fun t lt => (ih t lt).1)
    obtain ⟨v,w⟩ := h.upperGap j (k/2) (fun t lt => (ih t lt).2)
    have := h.inverse (j+k) j
    refine ⟨?_,by omega⟩
    by_contra bad
    have x := h.inverse j (gap b j - 1)
    have y := h.inverse (j+k) (gap b (j+k) - 1)
    have p := ih (gap b j - 1) (by omega)
    have q := ih (gap b (j+k) - 1) (by omega)
    have dx : gap b (j+k)-1 = gap b j-1 + 2*r := by omega
    have b1 : err b k (gap b j-1) = 2*(r:ℤ) := by unfold err;omega
    have b2 : err b k (gap b (j+k)-1) = 2*(r:ℤ) := by unfold err;omega
    rw [dx] at b2
    have := h.tent _ r e b1 b2
    have := (h.enclosure hk (gap b j-1)).2
    omega
end KimberlingMosesUnitSolution
