import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FourierTraceLocalization

/-! A uniform bound for the literal compact graph readouts gives the
same summable reference-resolvent majorant for all original surfaces. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory UnitAddTorus

namespace WP.V5.Spectral.SchulzeExact

local instance uniformChartResolventHaarMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev SquareL2 :=
  Lp ℂ 2 (Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1))

/-- The same measured chart basis supplies a common summable diagonal
bound for the actual adjoint negative-resolvent cutoffs. -/
theorem affine_chart_resolvent_shared_diagonal_bound {P : Type*} {H : P → Type*}
    [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)] [∀ p, CompleteSpace (H p)]
    (S : ∀ p, H p →L[ℂ] H p) (U : ∀ p, H p →L[ℂ] SquareL2)
    (M : ℝ) (hAdj : ∀ p, (S p).adjoint = S p)
    (hFactor : ∀ p, ∃ V : H p →L[ℂ] SquareL2, ‖V‖ ≤ M ∧
      (U p).comp (S p) = compactChartFourierSmoothing.comp V) :
    ∃ b : (Fin 2 → ℤ) → ℝ, Summable b ∧ ∀ k p,
      ‖S p ((U p).adjoint ((mFourierBasis (d := Fin 2)) k))‖ ^ 2 ≤ b k := by
  let V (p : P) := (hFactor p).choose
  let D (p : P) := (V p).adjoint
  have hD (p : P) : ‖D p‖ ≤ M := by
    change ‖(V p).adjoint‖ ≤ M
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact (hFactor p).choose_spec.1
  have hE (p : P) : (S p).comp (U p).adjoint = (D p).comp compactChartFourierSmoothing := by
    have h := congrArg (fun T : H p →L[ℂ] SquareL2 => T.adjoint) (hFactor p).choose_spec.2
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hAdj p,
      compactChartFourierSmoothing_adjoint] at h
    exact h
  obtain ⟨b,hb,hB⟩ := compactChartFourierSmoothing_uniform_majorant D M hD
  refine ⟨b,hb,?_⟩
  intro k p
  change ‖((S p).comp (U p).adjoint) ((mFourierBasis (d := Fin 2)) k)‖ ^ 2 ≤ b k
  rw [hE,ContinuousLinearMap.comp_apply]
  exact hB k p

end WP.V5.Spectral.SchulzeExact
