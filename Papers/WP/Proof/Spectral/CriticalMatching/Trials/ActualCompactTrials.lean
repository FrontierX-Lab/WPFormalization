import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Papers.WP.Proof.Spectral.CriticalMatching.Projection.CompactCoreApproximation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalTrials
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalProjection
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- ONE genuine smooth compact function on the actual quotient, with its
literal descended differential and actual normalized observation/residual.
The input eigenvector and nonzero observation remain explicit. -/
theorem actual_raw_compact_trial (β : ℝ) (e h : ActualPDE.L2Space Γ)
    (he : e ∈ eigenspace (ActualOperator.laplacian Γ hG) β)
    (hobs : inner ℂ h e ≠ 0) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ u v : ActualPDE.Surface Γ → ℂ,
      ∃ hu : ActualPDE.IsSmoothSquareIntegrable Γ u,
      ∃ hv : MemLp v 2 (ActualPDE.surfaceArea Γ),
        HasCompactSupport u ∧
        (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z)) ∧
        inner ℂ h (hu.2.toLp u) = 1 ∧
        ‖hv.toLp v-(β : ℂ) • hu.2.toLp u‖ < ζ := by
  obtain ⟨p,hp,ho,hr⟩ := actual_compactCore_observation_approximation Γ hG β e h he hobs ζ hζ
  obtain ⟨u,v,hu,hv,hcu,hd,hup,hvp⟩ := (compactCoreGraph_mem_iff Γ p).mp hp
  refine ⟨u,v,hu,hv,hcu,hd,?_,?_⟩
  · simpa only [hup] using ho
  · simpa only [hup,hvp] using hr

/-- A represented compact differential pair has the actual Laplacian value
on its actual domain; the second raw function is not an arbitrary label. -/
theorem compact_pair_actual_operator (p : ActualOperator.H Γ × ActualOperator.H Γ)
    (hp : p ∈ ActualOperator.compactCorePairs Γ) :
    ∃ hd : p.1 ∈ (ActualOperator.laplacian Γ hG).domain,
      ActualOperator.laplacian Γ hG ⟨p.1,hd⟩ = p.2 := by
  have hg := compactCore_pair_in_actual_graph Γ hG p ((compactCoreGraph_mem_iff Γ p).mpr hp)
  obtain ⟨w,hw,hAw⟩ := (LinearPMap.mem_graph_iff (ActualOperator.laplacian Γ hG)).mp hg
  have hd : p.1 ∈ (ActualOperator.laplacian Γ hG).domain := hw ▸ w.property
  refine ⟨hd,?_⟩
  have he : w=⟨p.1,hd⟩ := Subtype.ext hw
  simpa only [he] using hAw

end WP.V5.Stage1.CriticalTrials
