import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndInclusion
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompactCutoffLaplacian
import Mathlib.Tactic.LinearCombination

/-! An elementary end shares the actual upstairs differential chart with
its original surface. The cutoff commutator is expressed in that chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Complex
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The pullback to a genuine subgroup quotient has literally the same
smooth representative on the upstairs half-plane. -/
theorem zeroExtendedLift_end_inclusion (u : ActualPDE.Surface G → ℂ) :
    ActualPDE.zeroExtendedLift H (u ∘ SubgroupLoops.inclusion H G hHG) =
      ActualPDE.zeroExtendedLift G u := by
  funext z
  by_cases hz : 0 < z.im
  · simp only [ActualPDE.zeroExtendedLift,dif_pos hz,Function.comp_apply,
      SubgroupLoops.inclusion_projection]
  · simp only [ActualPDE.zeroExtendedLift,dif_neg hz]

/-- The exact original end cutoff graph product has a commutator depending
only on the cutoff derivatives and the original compact test and its first
derivatives on the common physical lift. -/
theorem original_end_cutoff_graph_product
    (u v : ActualPDE.Surface G → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable G u)
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression G u z = v (OrbitSurface.projection G z))
    (χ : ActualPDE.Surface H → ℂ)
    (hχ : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift H χ) ActualPDE.upperHalfPlaneSet)
    (z : ℍ) :
    let e := SubgroupLoops.inclusion H G hHG
    let c := ActualPDE.zeroExtendedLift H χ
    let U := ActualPDE.zeroExtendedLift G u
    let f (p : ActualPDE.Surface H) := χ p * u (e p)
    ActualPDE.positiveHyperbolicExpression H f z -
      χ (OrbitSurface.projection H z) * v (OrbitSurface.projection G z) =
      ActualPDE.positiveHyperbolicExpression H χ z * u (OrbitSurface.projection G z) -
        2 * ((z.im : ℂ)^2) *
          (chartDirectionalDerivative 1 c (z : ℂ) * chartDirectionalDerivative 1 U (z : ℂ) +
            chartDirectionalDerivative I c (z : ℂ) * chartDirectionalDerivative I U (z : ℂ)) := by
  dsimp only
  let e := SubgroupLoops.inclusion H G hHG
  let c := ActualPDE.zeroExtendedLift H χ
  let U := ActualPDE.zeroExtendedLift G u
  let f (p : ActualPDE.Surface H) := χ p * u (e p)
  have hF : ActualPDE.zeroExtendedLift H f = c * U := by
    funext w
    by_cases hw : 0 < w.im
    · simp only [f,c,U,e,ActualPDE.zeroExtendedLift,dif_pos hw,Pi.mul_apply,
        SubgroupLoops.inclusion_projection]
    · simp only [f,c,U,ActualPDE.zeroExtendedLift,dif_neg hw,Pi.mul_apply,mul_zero]
  have hPos : 0 < (z : ℂ).im := z.im_pos
  have hz : c (z : ℂ) = χ (OrbitSurface.projection H z) := by
    simp only [c,ActualPDE.zeroExtendedLift,dif_pos hPos]
  have hu₀ : U (z : ℂ) = u (OrbitSurface.projection G z) := by
    simp only [U,ActualPDE.zeroExtendedLift,dif_pos hPos]
  have hZ := actual_compact_cutoff_euclidean_laplacian G u v hu hΔ c hχ z
  change Laplacian.laplacian (c * U) (z : ℂ) =
    Laplacian.laplacian c (z : ℂ) * U (z : ℂ) -
      c (z : ℂ) * ((z.im : ℂ)^2)⁻¹ * v (OrbitSurface.projection G z) +
        2 * (chartDirectionalDerivative 1 c (z : ℂ) * chartDirectionalDerivative 1 U (z : ℂ) +
          chartDirectionalDerivative I c (z : ℂ) * chartDirectionalDerivative I U (z : ℂ)) at hZ
  change -((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian (ActualPDE.zeroExtendedLift H f) (z : ℂ) -
      χ (OrbitSurface.projection H z) * v (OrbitSurface.projection G z) =
    (-((z.im ^ 2 : ℝ) : ℂ) * Laplacian.laplacian c (z : ℂ)) * u (OrbitSurface.projection G z) -
      2 * ((z.im : ℂ)^2) *
        (chartDirectionalDerivative 1 c (z : ℂ) * chartDirectionalDerivative 1 U (z : ℂ) +
          chartDirectionalDerivative I c (z : ℂ) * chartDirectionalDerivative I U (z : ℂ))
  rw [hF,hZ,← hz,← hu₀,Complex.ofReal_pow]
  have hY : (z.im : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr z.im_pos.ne')
  have hCan : (z.im : ℂ)^2 * ((z.im : ℂ)^2)⁻¹ = 1 := mul_inv_cancel₀ hY
  linear_combination (c (z : ℂ) * v (OrbitSurface.projection G z)) * hCan

/-- A varying surface's compact graph test remains compactly supported
after applying the end cutoff, if the support lies in the closed part of
the end where the original inclusion is a closed embedding. -/
theorem hasCompactSupport_end_cutoff_pullback
    (u : ActualPDE.Surface G → ℂ) (hu : HasCompactSupport u)
    (χ : ActualPDE.Surface H → ℂ) (K : Set (ActualPDE.Surface H))
    (hχ : tsupport χ ⊆ K)
    (he : Topology.IsClosedEmbedding (fun p : K => SubgroupLoops.inclusion H G hHG p.val)) :
    HasCompactSupport (fun p : ActualPDE.Surface H => χ p * u (SubgroupLoops.inclusion H G hHG p)) := by
  let e := SubgroupLoops.inclusion H G hHG
  let F (p : ActualPDE.Surface H) := χ p * u (e p)
  let A := (fun p : K => e p.val) ⁻¹' tsupport u
  have hA : IsCompact A := he.isCompact_preimage hu
  have hAI : IsCompact (Subtype.val '' A) := hA.image continuous_subtype_val
  refine hAI.of_isClosed_subset isClosed_closure ?_
  have h₀ : Function.support F ⊆ Subtype.val '' A := by
    intro p hp
    have hProd : χ p * u (e p) ≠ 0 := hp
    have hpK : p ∈ K := hχ (subset_closure (show p ∈ Function.support χ from
      fun h => hProd (by rw [h,zero_mul])))
    have huK : e p ∈ tsupport u := subset_closure (show e p ∈ Function.support u from
      fun h => hProd (by rw [h,mul_zero]))
    exact ⟨⟨p,hpK⟩,huK,rfl⟩
  exact closure_minimal h₀ hAI.isClosed

end WP.V5.Spectral.SchulzeExact
