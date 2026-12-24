import Papers.WP.Proof.External.Classical.ActualClosedFormTopPowers
import Papers.WP.Proof.External.Classical.ActualShiftedClosedRepresentative

/-! A form-level comparison on a single chart complex computes the WP
mass using the actual quotient classes and the weighted fundamental pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.Cohomology.OpenAtlasIntegralCutoff

open MeasureTheory Set
variable {Q ι A : Type} [MeasurableSpace Q] [Fintype ι] {g n : ℕ}
    {C : OpenSmoothChartArrows ι A (RealChartPoint (2 * WP.dimension g n))}
    (P : OpenAtlasIntegralCutoff C) (G : ι → Type) [∀ i, Fintype (G i)]

set_option synthInstance.maxHeartbeats 160000 in
-- The quotient map on closed forms computes a component in the graded ring.
set_option maxHeartbeats 1600000 in
-- Match the actual multiplication and top summand of the same complex.
theorem shifted_mass_of_local_forms (ν : Measure Q) [IsFiniteMeasure ν]
    (hS : C.exactForms (2 * WP.dimension g n) ≤
      LinearMap.ker ((P.topIntegral G).comp (C.closedForms (2 * WP.dimension g n)).subtype))
    (κ : C.evenClass 1) (w Ω : C.closedForms 2) (ψ : Fin n → C.closedForms 2)
    (hW : (C.exactForms 2).mkQ w = (2 * Real.pi ^ 2) • κ)
    (L : Fin n → ℝ) (η : C.forms 1)
    (he : C.differential 1 η = Ω.val - (w + ∑ i, (L i ^ 2 / 2) • ψ i).val)
    (hv : P.LocalVolumeComparison G ν (C.symplecticPower Ω (WP.dimension g n)).val
      (WP.dimension g n).factorial) :
    let D := C.actualDMClasses (g := g) (n := n) (P.cohomologyTopIntegral G hS)
      κ ((C.exactForms 2).mkQ w) (fun i => (C.exactForms 2).mkQ (ψ i)) hW
    (ν univ).toReal = D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^
      WP.dimension g n) / (WP.dimension g n).factorial := by
  change (ν univ).toReal = C.integrateEven _ (P.cohomologyTopIntegral G hS)
    ((C.evenCohomologyClass 1 w + ∑ i, (L i ^ 2 / 2) • C.evenCohomologyClass 1 (ψ i)) ^
      WP.dimension g n) / (WP.dimension g n).factorial
  rw [← C.shifted_representative w Ω ψ (fun i => L i ^ 2 / 2) η he, C.class_pow_integral]
  exact P.localVolumeComparison_mass G ν _ _ hv

end WP.Geometry.Cohomology.OpenAtlasIntegralCutoff
