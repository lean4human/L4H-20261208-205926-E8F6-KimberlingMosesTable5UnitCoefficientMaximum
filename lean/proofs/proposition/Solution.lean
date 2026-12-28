import Target
import WindowBound

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk a b h
  by_cases e : k%4=0
  · refine ⟨h.initial,fun n => ?_⟩
    have := (h.four_all hk (k/4) (by omega) n).1
    have := h.equation n
    have := h.lowerB n
    have := h.lowerB (n+k)
    omega
  exact h.resultNonzeroModFour e
