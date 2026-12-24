import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.InteriorWeakDensity
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualInjectiveEnergyBudget

/-! An actual injective cell wholly inside an arbitrary invariant quotient
domain has energy at most its original fundamental-domain energy. This is
applicable to actual trimmed domains without pretending their boundary is
geodesic or invoking a Neumann realization on them. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel ConvexDomain

theorem actual_interior_injective_piece_energy_le (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (C : Set ℍ) (hInv : Invariant Gamma C) (hI : (interior C).Nonempty)
    (u : Space Gamma C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Gamma C hI u) gx gy)
    (S : Set ℍ) (hS : MeasurableSet S) (hSC : S ⊆ interior C)
    (hinj : InjOn (OrbitSurface.projection Gamma) S) :
    actualWeakPieceEnergy S gx gy ≤ domainGradientEnergy Gamma C gx gy := by
  let f := (interior C).indicator (fun z : ℍ => ENNReal.ofReal (z.im ^ 2 *
    (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)))
  have hf := actual_interior_weak_density_aemeasurable Gamma C hI u gx gy hw
  have hbudget := actual_injective_lintegral_le_fundamentalDomain Gamma S hS hinj f hf
    (actual_interior_weak_density_deck_invariant Gamma C hInv hI u gx gy hw)
  have hpiece : (∫⁻ z in S, f z) = actualWeakPieceEnergy S gx gy := by
    apply setLIntegral_congr_fun hS
    intro z hz
    exact indicator_of_mem (hSC hz) _
  have hfull : (∫⁻ z in OrbitSurface.fundamentalDomain Gamma, f z) ≤
      domainGradientEnergy Gamma C gx gy := by
    dsimp only [f]
    rw [lintegral_indicator isOpen_interior.measurableSet,
      Measure.restrict_restrict isOpen_interior.measurableSet]
    change (∫⁻ z in interior C ∩ OrbitSurface.fundamentalDomain Gamma,
      ENNReal.ofReal _) ≤ ∫⁻ z in OrbitSurface.fundamentalDomain Gamma ∩ C,
        ENNReal.ofReal _
    apply lintegral_mono_set
    exact fun z hz => ⟨hz.2, interior_subset hz.1⟩
  rw [hpiece] at hbudget
  exact hbudget.trans hfull

end WP.V5.Stage1.FermiCollar
