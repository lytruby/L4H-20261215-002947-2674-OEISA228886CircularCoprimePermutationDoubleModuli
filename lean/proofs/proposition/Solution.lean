import Target

theorem e2674_rot : finRotate 3 1 = Fin.last 2 := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨e, h0, h2, hall⟩ := h 2 (by norm_num)
  have h1 : e 1 = 1 := by
    have a : e 1 ≠ e 0 := e.injective.ne (by decide)
    have b : e 1 ≠ e (Fin.last 2) := e.injective.ne (by decide)
    rw [h0] at a
    rw [h2] at b
    revert a b
    generalize e 1 = x
    revert x
    decide
  have key := (hall 1).1
  rw [e2674_rot, h1, h2] at key
  norm_num at key
