import Target

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}
def gap (b : Nat → Nat) (j : Nat) := b j - (j+1)

theorem lowerB (h : KimberlingMosesUnitSolution k a b) (j : Nat) :
    b j = j+1+gap b j := by
  have aux : j+1 ≤ b j := by
    induction j with
    | zero => exact h.b_positive 0
    | succ j ih =>
      have : b j < b (j+1) := h.b_increasing (Nat.lt_succ_self j)
      omega
  unfold gap
  omega

theorem stepB (h : KimberlingMosesUnitSolution k a b) (j : Nat) :
    b (j+1) = b j + 1 ∨ (b (j+1) = b j + 2 ∧ ∃ i, a i = b j + 1) := by
  have hlt : b j < b (j+1) := h.b_increasing (Nat.lt_succ_self j)
  have mid (x : Nat) (l : b j < x) (r : x < b (j+1)) : ∃ i, a i = x := by
    rcases h.covers x (by omega) with ha|⟨u,hu⟩
    · exact ha
    · by_cases e : u ≤ j
      · have := h.b_increasing.monotone e
        omega
      · have := h.b_increasing.monotone (show j+1 ≤ u by omega)
        omega
  by_cases e : b (j+1) = b j + 1
  · exact .inl e
  obtain ⟨i,hi⟩ := mid (b j + 1) (by omega) (by omega)
  refine .inr ⟨?_,i,hi⟩
  by_contra bad
  obtain ⟨u,hu⟩ := mid (b j + 2) (by omega) (by omega)
  have lt : i < u := h.a_increasing.lt_iff_lt.mp (by omega)
  have e1 := h.b_increasing lt
  have e2 := h.b_increasing (Nat.add_lt_add_right lt k)
  have := h.equation i
  have := h.equation u
  omega

theorem cut (h : KimberlingMosesUnitSolution k a b) (j i : Nat) :
    i < gap b j ↔ a i < b j := by
  induction j generalizing i with
  | zero =>
    have := h.a_positive i
    unfold gap
    rw [h.first_b]
    omega
  | succ j ih =>
    have e := h.lowerB j
    have f := h.lowerB (j+1)
    have ne := h.disjoint i j
    rcases h.stepB j with s|⟨s,u,hu⟩
    · have := ih i
      omega
    · have t : u = gap b j := by
        have := ih u
        by_contra bad
        have hlt := h.a_increasing (show gap b j < u by omega)
        have ht := h.disjoint (gap b j) j
        have := ih (gap b j)
        omega
      have := h.a_increasing.le_iff_le (a := i) (b := u)
      omega
end KimberlingMosesUnitSolution

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}
theorem initial (h : KimberlingMosesUnitSolution k a b) : a 0 = k + 2 := by
  have := h.cut k 0
  have := h.equation 0
  rw [Nat.zero_add,h.first_b] at this
  have := h.lowerB k
  omega

theorem inverse (h : KimberlingMosesUnitSolution k a b) (j i : Nat) :
    i < gap b j ↔ i + k + 1 + gap b i + gap b (i+k) ≤ j := by
  have e := h.lowerB j
  have e₁ := h.lowerB i
  have e₂ := h.lowerB (i+k)
  have f := h.equation i
  have g := h.cut j i
  have n := h.disjoint i j
  have next : gap b j ≤ i → b j ≤ a i - (i - gap b j) - 1 := by
    intro l
    have t := h.cut j (gap b j)
    have ne := h.disjoint (gap b j) j
    have aux (v : Nat) : a (gap b j) + v ≤ a (gap b j + v) := by
      induction v with
      | zero => simp
      | succ v ih =>
        have lt : a (gap b j + v) < a (gap b j + (v+1)) :=
          h.a_increasing (by omega)
        omega
    have r := aux (i - gap b j)
    rw [Nat.add_sub_of_le l] at r
    omega
  constructor
  · intro lt
    have t := h.cut j (gap b j - 1)
    have aux (v : Nat) : a i + v ≤ a (i + v) := by
      induction v with
      | zero => simp
      | succ v ih =>
        have hlt : a (i+v) < a (i+(v+1)) := h.a_increasing (by omega)
        omega
    have r := aux (gap b j - 1 - i)
    rw [Nat.add_sub_of_le (show i ≤ gap b j - 1 by omega)] at r
    omega
  · intro l
    by_contra bad
    have := next (by omega)
    omega
end KimberlingMosesUnitSolution

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}

theorem lowerGap (h : KimberlingMosesUnitSolution k a b) (j : Nat)
    (ih : ∀ t < j, gap b t + gap b (t+k) ≤ t) :
    j ≤ 2 * gap b j + k ∧ j ≤ 2 * gap b (j+k) := by
  constructor
  · by_contra bad
    have := ih (gap b j) (by omega)
    have := h.inverse j (gap b j)
    omega
  · by_contra bad
    have := ih (gap b (j+k)) (by omega)
    have := h.inverse (j+k) (gap b (j+k))
    omega

theorem upperGap (h : KimberlingMosesUnitSolution k a b) (j q : Nat)
    (ih : ∀ t < j, t ≤ gap b t + gap b (t+k) + q) :
    (gap b j = 0 ∨ 2 * gap b j + k ≤ j+1+q) ∧
    2 * gap b (j+k) ≤ j+1+q := by
  constructor
  · by_cases z : gap b j = 0
    · exact .inl z
    right
    have := h.inverse j (gap b j - 1)
    have := ih (gap b j - 1) (by omega)
    omega
  · by_cases z : gap b (j+k) = 0
    · omega
    have := h.inverse (j+k) (gap b (j+k) - 1)
    have := ih (gap b (j+k) - 1) (by omega)
    omega

theorem boundOdd (h : KimberlingMosesUnitSolution k a b) (hk : k % 2 = 1)
    (j : Nat) : gap b j + gap b (j+k) ≤ j ∧ j ≤ gap b j + gap b (j+k) + k/2 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨l,r⟩ := h.lowerGap j (fun t lt => (ih t lt).1)
    obtain ⟨u,v⟩ := h.upperGap j (k/2) (fun t lt => (ih t lt).2)
    have := h.inverse (j+k) j
    omega

theorem resultOdd (h : KimberlingMosesUnitSolution k a b) (hk : k % 2 = 1) :
    a 0 = k + 2 ∧ ∀ n : Nat, (a n : Int) - 3 * (n : Int) ≤ (k : Int) + 2 := by
  refine ⟨h.initial, fun n => ?_⟩
  have := h.equation n
  have := h.lowerB n
  have := h.lowerB (n+k)
  have := h.boundOdd hk n
  omega
end KimberlingMosesUnitSolution

namespace KimberlingMosesUnitSolution
variable {k : Nat} {a b : Nat → Nat}

theorem boundTwo (h : KimberlingMosesUnitSolution k a b) (hk : k % 4 = 2)
    (j : Nat) : gap b j + gap b (j+k) ≤ j ∧
      j ≤ gap b j + gap b (j+k) + k/2 ∧
      (j = gap b j + gap b (j+k) + k/2 → j%2 = 0) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨l,r⟩ := h.lowerGap j (fun t lt => (ih t lt).1)
    obtain ⟨u,v⟩ := h.upperGap j (k/2) (fun t lt => (ih t lt).2.1)
    have := h.inverse (j+k) j
    refine ⟨?_,by omega,by omega⟩
    by_contra bad
    have w := h.inverse j (gap b j - 1)
    have y := h.inverse (j+k) (gap b (j+k) - 1)
    have e := ih (gap b j - 1) (by omega)
    have f := ih (gap b (j+k) - 1) (by omega)
    have dx : gap b (j+k) = gap b j + k/2 := by omega
    have eq : gap b j - 1 = gap b (gap b j - 1) + gap b (gap b j - 1+k) + k/2 := by omega
    have er : gap b (j+k) - 1 = gap b (gap b (j+k) - 1) +
        gap b (gap b (j+k) - 1+k) + k/2 := by omega
    have := e.2.2 eq
    have := f.2.2 er
    omega

theorem resultNonzeroModFour (h : KimberlingMosesUnitSolution k a b) (hk : k % 4 ≠ 0) :
    a 0 = k + 2 ∧ ∀ n : Nat, (a n : Int) - 3 * (n : Int) ≤ (k : Int) + 2 := by
  by_cases p : k%2 = 1
  · exact h.resultOdd p
  refine ⟨h.initial, fun n => ?_⟩
  have := h.equation n
  have := h.lowerB n
  have := h.lowerB (n+k)
  have := (h.boundTwo (by omega) n).1
  omega
end KimberlingMosesUnitSolution
