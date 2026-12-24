import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCuffPeriod
import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Geometry.HyperbolicClassification

/-! The moving eigenperiod is the exact physical length of the original
cuff word, with its derivative in the same actual relative shape chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Local.BorderedWP.TraceCoordinates (projective_class_neg_eq)
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.VertexRoot
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

namespace WP.V5.Brownian.BC.FiniteForestGeometry

/-- The reference actual cuff's own deck element yields a smooth moving
axial frame and the derivative of the literal physical PSL length. -/
theorem actual_finite_shape_physical_cuff_period_jet {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (γ : R.val.cusps.lift.group) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (z : ℝ → Coordinates s) (hz : ContDiffAt ℝ 1 z 0)
    (hz₀ : z 0 = bcFiniteForestLogLambdaRatios s x) :
    let w := (actualFiniteShapeWordEquiv x R.val).symm (R.val.cusps.lift.equivalence γ)
    let V := conjugator (γ : SL(2, ℝ)) hγ
    let ℓ := translationLength (γ : SL(2, ℝ))
    ∃ (E : ℝ → SL(2, ℝ)) (L : ℝ → ℝ) (dL : ℝ),
      E 0 = 1 ∧ L 0 = ℓ ∧ (∀ j k, ContDiffAt ℝ 1 (fun t => E t j k) 0) ∧
      HasDerivAt L dL 0 ∧
      HasDerivAt (fun t => physicalLength (project (actualFiniteShapeRelativeWordSL s (z t) w)))
        dL 0 ∧
      (∀ᶠ t in 𝓝 0, 0 < L t ∧
        actualFiniteShapeAxialWord (z t) (V * E t) w = project (diagonal (L t))) := by
  intro w V ℓ
  let B (t : ℝ) := actualFiniteShapeRelativeWordSL s (z t) w
  have hB : project (B 0) = project (γ : SL(2, ℝ)) := by
    change project (actualFiniteShapeRelativeWordSL s (z 0) w) = _
    rw [hz₀,actual_finite_shape_relative_word_projects s x hx R.val]
    change ((actualFiniteShapeWordEquiv x R.val w) : PSL2) =
      (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2)
    rw [R.val.cusps.lift.projects]
    exact congrArg Subtype.val ((actualFiniteShapeWordEquiv x R.val).apply_symm_apply _)
  have hγLength : ℓ = traceLength (γ : SL(2, ℝ)) := translationLength_eq_traceLength _ hγ
  have hNormal : project (V⁻¹ * B 0 * V) = project (diagonal ℓ) := by
    have hForm := conjugator_spec (γ : SL(2, ℝ)) hγ
    have hProj : project (γ : SL(2, ℝ)) = project (V * diagonal ℓ * V⁻¹) := by
      rw [hγLength]
      rcases hForm with h | h
      · exact congrArg project h
      · exact (congrArg project h).trans (projective_class_neg_eq _)
    simp only [map_mul,map_inv,hB,hProj]
    group
  obtain ⟨E,L,hE₀,hL₀,hL,hE,hNear⟩ := actual_finite_shape_exists_moving_axial_period s z hz
    w V ℓ (translationLength_pos _ hγ) hNormal
  have hD : DifferentiableAt ℝ L 0 := hL.differentiableAt (by norm_num)
  refine ⟨E,L,deriv L 0,hE₀,hL₀,hE,hD.hasDerivAt,?_,hNear⟩
  apply hD.hasDerivAt.congr_of_eventuallyEq
  filter_upwards [hNear] with t ht
  let F := V * E t
  have ht' : project (F⁻¹ * B t * F) = project (diagonal (L t)) := ht.2
  have hEq : project (B t) = project F * project (diagonal (L t)) * (project F)⁻¹ := by
    rw [←ht']
    simp only [map_mul,map_inv]
    group
  change physicalLength (project (B t)) = L t
  rw [hEq,physicalLength_conjugate]
  exact (translationLength_diagonal (L t)).trans (abs_of_pos ht.1)

end WP.V5.Brownian.BC.FiniteForestGeometry
