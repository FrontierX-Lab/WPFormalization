import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutChamberTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNUnitLambdaTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeUnitLogLambdaTrace

/-! Original type-preserving twist side rows are the same physical log-lambda
readout of the original shape words after the exact moving plane normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC

/-- The original physical twist transports the row of a fixed cusp chamber,
keeping the literal positive peripheral width throughout the deformation. -/
theorem exists_actual_origin_wp_twist_normalized_row {R : CofiniteSurfaceGroup}
    (a : PSLAxis R.val) (D : CutSides a)
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho : Representation R) (σ : ℝ → Representation R) (Q : SL(2, ℝ))
    (hSep : SeparatingPresentation.{0} D) (hTw : ∀ t, SeparatingTwistRelation D rho (σ t) Q t)
    (d : Deck R.val) (x : CutTree.Vertex R.val (fun _ : Fin 1 => a)) (hx : d • x = x)
    (M : SL(2, ℝ)) (hM : project M * rho.hom d * (project M)⁻¹ = project (unipotent 1)) :
    ∃ M' : ℝ → SL(2, ℝ), ∀ t, project (M' t) * (σ t).hom d * (project (M' t))⁻¹ =
      project (unipotent 1) := by
  have h (t : ℝ) : ∃ M' : SL(2, ℝ),
      project M' * (σ t).hom d * (project M')⁻¹ = project (unipotent 1) := by
    obtain ⟨hT,_,hTransport⟩ := actual_origin_singleton_twist_chamber_transport a D hSimple
      rho (σ t) Q t hSep (hTw t)
    let w := original_singleton_physical_weight a D rho Q t
    let q := treePathProduct hT w (actualSingleCutComponentEquiv R.val a D.left) x
    obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective q
    have hP : project B = q := hB
    refine ⟨M * B⁻¹,actual_origin_singleton_twist_preserves_peripheral_normalization
      rho (σ t) d B M _ hM ?_⟩
    rw [hP]
    have he := hTransport d x
    rwa [hx] at he
  choose M' hM' using h
  exact ⟨M',hM'⟩

namespace FiniteForestGeometry

open Common VertexRoot FiniteForestCoding

/-- The exact marked plane conjugacy makes the side lambda computed by the
true FN deformation equal to the fixed original shape word log-lambda. -/
theorem actual_finite_wp_side_lambda_of_marked_path {s : Shape} (z : ℝ → Coordinates s)
    (a b : FreeGroup (LeafIndex s)) (Q M N : ℝ → SL(2, ℝ)) (A B : ℝ → PSL2)
    (hA : ∀ᶠ t in 𝓝 0, (project (Q t))⁻¹ * A t * project (Q t) =
      project (actualFiniteShapeRelativeWordSL s (z t) a))
    (hB : ∀ᶠ t in 𝓝 0, (project (Q t))⁻¹ * B t * project (Q t) =
      project (actualFiniteShapeRelativeWordSL s (z t) b))
    (hM : ∀ t, project (M t) * A t * (project (M t))⁻¹ = project (unipotent 1))
    (hN : ∀ t, project (N t) * B t * (project (N t))⁻¹ = project (unipotent 1)) :
    (fun t => actualFiniteShapeUnitLogLambda s (z t) a b) =ᶠ[𝓝 0]
      (fun t => Real.log (actualOriginPhysicalLambda (M t) (N t))) := by
  filter_upwards [hA,hB] with t ha hb
  have hM' : project (M t * Q t) * project (actualFiniteShapeRelativeWordSL s (z t) a) *
      (project (M t * Q t))⁻¹ = project (unipotent 1) := by
    rw [←ha,map_mul,←hM t]
    group
  have hN' : project (N t * Q t) * project (actualFiniteShapeRelativeWordSL s (z t) b) *
      (project (N t * Q t))⁻¹ = project (unipotent 1) := by
    rw [←hb,map_mul,←hN t]
    group
  have hSq := actual_origin_unit_lambda_square_eq_trace (M t * Q t) (N t * Q t)
    (actualFiniteShapeRelativeWordSL s (z t) a) (actualFiniteShapeRelativeWordSL s (z t) b) hM' hN'
  rw [actualFiniteShapeUnitLogLambda,←hSq,actual_origin_physical_lambda_right_frame,Real.sqrt_sq]
  exact abs_nonneg _

end FiniteForestGeometry
end WP.V5.Brownian.BC
