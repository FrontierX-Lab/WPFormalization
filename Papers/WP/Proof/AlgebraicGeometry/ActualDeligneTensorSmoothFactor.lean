import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTensorConnectionDifference

/-! A comparison with known lines proves smoothness of the prescribed remaining transitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Cohomology ContinuousAlternatingMap
open scoped ContDiff Topology

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {M N : OpenComplexLineFrames C}

theorem smoothFactor (L N : OpenComplexLineFrames C) (m : A → E → ℂ)
    (v : I → E → ℂ) (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (C.chart i))
    (hn : ∀ i x, x ∈ C.chart i → v i x ≠ 0)
    (h : ∀ a x, x ∈ C.overlap a → L.changeFrame a x * v (C.source a) x =
      m a x * N.changeFrame a x * v (C.target a) (C.arrow a x)) :
    ∃ M : OpenComplexLineFrames C, M.changeFrame = m ∧ Nonempty (OpenComplexLineFrameIso L
      (M.tensor N)) := by
  have hm : ∀ a, ContDiffOn ℝ ∞ (m a) (C.overlap a) := by
    intro a
    have ht := (hv (C.target a)).comp (C.smooth a) (C.mapsTo a)
    have hs := (hv (C.source a)).mono (C.overlapSub a)
    refine (((L.smooth a).mul hs).mul (((N.smooth a).mul ht).inv ?_)).congr ?_
    · intro x hx
      exact mul_ne_zero (N.nonzero a x hx) (hn _ _ (C.mapsTo a hx))
    · intro x hx
      rw [Pi.inv_apply, ← div_eq_mul_inv]
      apply (eq_div_iff (mul_ne_zero (N.nonzero a x hx) (hn _ _ (C.mapsTo a hx)))).2
      exact (mul_assoc _ _ _).symm.trans (h a x hx).symm
  have he : ∀ a x, x ∈ C.overlap a → m a x ≠ 0 := by
    intro a x hx hm'
    have H := h a x hx
    rw [hm', zero_mul, zero_mul] at H
    exact mul_ne_zero (L.nonzero a x hx) (hn _ _ (C.overlapSub a hx)) H
  exact ⟨⟨m,hm,he⟩,rfl,⟨⟨v,hv,hn,h⟩⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
