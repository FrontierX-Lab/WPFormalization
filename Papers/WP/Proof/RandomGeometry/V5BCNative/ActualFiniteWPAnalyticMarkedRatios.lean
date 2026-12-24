import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCubicLambdas
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCubicCoordinateIndex
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginSeparatingTwistAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The actual local finite shape ratios are C¹ along any marked analytic
word deformation. Signed lifts and the continuous plane gauge do not affect
the fixed physical cusp trace coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups Topology ContDiff
open Filter
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial (trace_conjugate)
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot FiniteForestCoding CyclicReroot

private theorem lambda_square_trace_common_conj (Q A B : SL(2, ℝ)) :
    actualOriginUnitLambdaSquareTrace (Q * A * Q⁻¹) (Q * B * Q⁻¹) =
      actualOriginUnitLambdaSquareTrace A B := by
  rw [actualOriginUnitLambdaSquareTrace,actualOriginUnitLambdaSquareTrace,
    trace_conjugate,trace_conjugate]
  rw [show Q*A*Q⁻¹ * (Q*B*Q⁻¹) = Q*(A*B)*Q⁻¹ by group,trace_conjugate]

/-- The signed cusp trace coordinate is invariant under the actual common
projective conjugacy and under either independent lift sign. -/
theorem actual_finite_wp_cusp_trace_projective_conj (Q A B C D : SL(2, ℝ))
    (ha : project (Q * A * Q⁻¹) = project C) (hb : project (Q * B * Q⁻¹) = project D) :
    actualOriginUnitLambdaSquareTrace C D = actualOriginUnitLambdaSquareTrace A B := by
  rw [←lambda_square_trace_common_conj Q A B]
  rcases sl2_eq_or_eq_neg_of_projective_eq _ _ ha with hA | hA <;>
    rcases sl2_eq_or_eq_neg_of_projective_eq _ _ hb with hB | hB <;>
    rw [hA,hB] <;>
    simp [actualOriginUnitLambdaSquareTrace,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,
      mul_neg,neg_mul]

set_option maxHeartbeats 700000 in
-- Each original named ratio is read in the same analytic word family and marked strict cell.
/-- The actual strict log-ratio path is C¹ whenever the same marked words
have analytic SL lifts, regardless of the pointwise choice of root gauge. -/
theorem actual_finite_wp_marked_analytic_path_ratios_contDiffAt {s : Shape}
    (x : Coordinates s) (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (z : ℝ → Coordinates s) (rho : ℝ → FreeGroup (LeafIndex s) →* PSL2) (Q : ℝ → SL(2, ℝ))
    (hBase : z 0 = bcFiniteForestLogLambdaRatios s x)
    (hStrict : ∀ᶠ t in 𝓝 0, ∃ y : Coordinates s, StrictAdmissible 0 s y ∧
      bcFiniteForestLogLambdaRatios s y = z t)
    (hMark : ∀ᶠ t in 𝓝 0, ∀ w, (project (Q t))⁻¹ * rho t w * project (Q t) =
      project (actualFiniteShapeRelativeWordSL s (z t) w))
    (hAnalytic : ∀ w, ∃ L : ℝ → SL(2, ℝ), (∀ t, project (L t) = rho t w) ∧ ActualSLWordAnalytic L) :
    ContDiffAt ℝ 1 z 0 := by
  classical
  apply contDiffAt_pi.mpr
  intro i
  let c := (actualFiniteCubicCoordinateEquiv s).symm i
  obtain ⟨d,hd⟩ := actual_finite_shape_cubic_ratios_from_positive_fixed_words hx R c
  let w (j : Fin 3) := d j * actualFiniteShapePeripheralWord R.val
    (Fin.last (s.numLeaves+1)) * (d j)⁻¹
  have hL (j : Fin 3) := hAnalytic (w j)
  choose L hProject hAnalyticL using hL
  let v (t : ℝ) (j : Fin 3) := actualOriginUnitLambdaSquareTrace (L j t) (L (j+1) t)
  have hV : ∀ᶠ t in 𝓝 0, ∀ j : Fin 3,
      v t j = actualOriginUnitLambdaSquareTrace
        (actualFiniteShapeRelativeWordSL s (z t) (w j))
        (actualFiniteShapeRelativeWordSL s (z t) (w (j+1))) := by
    filter_upwards [hMark] with t ht j
    have he (j : Fin 3) : project ((Q t)⁻¹ * L j t * ((Q t)⁻¹)⁻¹) =
        project (actualFiniteShapeRelativeWordSL s (z t) (w j)) := by
      simpa only [map_mul,map_inv,inv_inv,hProject] using ht (w j)
    exact (actual_finite_wp_cusp_trace_projective_conj (Q t)⁻¹ _ _ _ _ (he j) (he (j+1))).symm
  have hPos (j : Fin 3) : 0 < v 0 j := by
    rw [hV.self_of_nhds j,hBase]
    exact (hd x hx R).2 j
  let l (t : ℝ) (j : Fin 3) := Real.log (Real.sqrt (v t j))
  have hD (j : Fin 3) : ContDiffAt ℝ 1 (fun t => l t j) 0 := by
    have hK : ContDiffAt ℝ 1 (fun t => v t j) 0 :=
      contDiffAt_actual_origin_unit_lambda_square_trace 0 (L j) (L (j+1))
        (fun a b => (hAnalyticL j a b 0).contDiffAt)
        (fun a b => (hAnalyticL (j+1) a b 0).contDiffAt)
    exact (hK.sqrt (hPos j).ne').log (Real.sqrt_pos.mpr (hPos j)).ne'
  apply (((hD 1).sub (hD 0)).prodMk ((hD 2).sub (hD 0))).congr_of_eventuallyEq
  filter_upwards [hStrict,hV] with t ht hvt
  obtain ⟨a,ha,haz⟩ := ht
  let _ : Fintype (Vertex (.inl (⟨s, a⟩ : FiniteTree))) := Fintype.ofFinite _
  obtain ⟨T⟩ := exists_actual_finite_normalized_realization ⟨⟨s, a⟩, ha⟩
  have hA := (hd a ha T).1
  rw [actual_finite_cubic_angles_coordinate,Equiv.apply_symm_apply] at hA
  have hF : z t i = bcAngleLogLambdaRatios (a i) := congrFun haz.symm i
  rw [hF,hA]
  dsimp only [l,actualFiniteShapeUnitLogLambda]
  rw [hvt 0,hvt 1,hvt 2,←haz]

end WP.V5.Brownian.BC.FiniteForestGeometry
