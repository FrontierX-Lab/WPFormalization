import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassRecord

/-! Descent from a high suffix crosses the seam exactly once. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}

theorem suffix_descent {j : Fin n} (hf : first c i) (hi : i < j)
    (hz : z c j ≤ z c (start c)) (hs : ∀ a ≥ j, z c i < z c a) :
    ∃ p : List (Dart n), Route c p (some (c.vertex j)) (some (c.vertex i)) ∧
      (p.length : ℤ) = z c j - z c i ∧ score c p = 1 := by
  obtain ⟨k, ht⟩ := target_exists_of_lower (hs j le_rfl)
  have hl := target_level ht
  rcases target_order ht with ⟨hjk, _⟩ | ⟨hkj, he⟩
  · obtain ⟨p, hp, hp', hh⟩ := suffix_descent hf (hi.trans hjk) (by omega)
      (fun a ha => hs a (hjk.le.trans ha))
    refine ⟨(j, false) :: p, prepend_target ht hp, by rw [List.length_cons]; omega, ?_⟩
    rw [score_cons, hh]
    simp [charge, layer_of_target ht hz, hjk.not_gt]
  have hki : k ≤ i := by
    by_contra! h
    have hh := he.2.2 (i.val + n) (by omega) (by omega)
    rw [show c.contour.corner (i.val + n) = c.contour.corner i.val from
      c.contour.periodic _, z_eq, z_eq] at hh
    exact (hs j le_rfl).not_ge hh
  obtain ⟨p, hp, hp', hh⟩ := prefix_descent hf hki (by omega)
  refine ⟨(j, false) :: p, prepend_target ht hp, by rw [List.length_cons]; omega, ?_⟩
  rw [score_cons, hh]
  simp [charge, layer_of_target ht hz, hkj]
termination_by n - j.val
decreasing_by omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
