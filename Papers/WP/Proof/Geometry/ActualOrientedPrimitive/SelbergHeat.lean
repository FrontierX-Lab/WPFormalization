import Papers.WP.Proof.Geometry.ActualOrientedPrimitive.Heat
import Papers.WP.Proof.External.ActualSelbergHeat

/-! The already approved classical actual Selberg identity, with its actual
unoriented heat term now identified with the paper's genuine oriented sum.
No new external theorem or desired-equality field is introduced. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.Geometry.ActualOrientedPrimitive
open HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.Task2.CoefficientsWindows

/-- Paper 19.14 with genuine oriented primitive classes, the same actual
Laplacian and scattering data, and all positive repetitions n+1. -/
theorem actual_selberg_heat_oriented (Γ : Subgroup SL(2, ℝ))
    [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ Set.univ ≠ ⊤)
    (z : ℂ) (hz : 0 < z.re) :
    regularizedSpectralHeat Γ C E hG z =
      ((OrbitSurface.area Γ Set.univ).toReal : ℂ) * hyperbolicPlaneHeatDensity z +
        ∑' p : Primitive Γ × ℕ, orientedRepetition Γ (geodesicHeatKernel z) p.1 p.2 := by
  rw [(full_oriented_heat Γ hf z hz).2.1]
  exact (WP.V5.Stage1.RegularizedHeat.Classical.actual_selberg_heat Γ C E hG hE hf z hz).2.2.2

/-- The same full four-term spectral identity, with the paper's iterated
oriented primitive and positive-repetition summation order. -/
theorem actual_selberg_heat_oriented_iterated (Γ : Subgroup SL(2, ℝ))
    [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ Set.univ ≠ ⊤)
    (z : ℂ) (hz : 0 < z.re) :
    regularizedSpectralHeat Γ C E hG z =
      ((OrbitSurface.area Γ Set.univ).toReal : ℂ) * hyperbolicPlaneHeatDensity z +
        ∑' u : Primitive Γ, ∑' n : ℕ, orientedRepetition Γ (geodesicHeatKernel z) u n := by
  rw [← full_oriented_heat_eq_iterated Γ hf z hz]
  exact (WP.V5.Stage1.RegularizedHeat.Classical.actual_selberg_heat Γ C E hG hE hf z hz).2.2.2

end WP.Geometry.ActualOrientedPrimitive
