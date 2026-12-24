import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.AreaNull
import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.FiniteAnchor
import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.Multiplicity
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The (X.4) implication from a finite root mean for the same actual Borel
bad-cap family. This leaves the geometric catalogue and its (X.3) estimate
as inputs and proves the whole mass-transport and all-cores step. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.BadCapAnchor

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.TupleIntegral

/-- A finite expected number of the same actual bad caps at the root yields
the simultaneous finite-area anchor supremum over all positive-area cores. -/
theorem actual_bad_cap_anchor_of_finite_root_mean
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (Caps : ∀ Γ : SurfaceGroup,Set (Set (OrbitSurface Γ)))
    (hFiniteArea : ∀ Γ A,A∈Caps Γ→area Γ A≠⊤)
    (hCov : ∀ Γ Δ : SurfaceGroup,
      let := metricSpaceFromSpecification Γ (C.geometry Γ)
      let := metricSpaceFromSpecification Δ (C.geometry Δ)
      ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ,MeasurePreserving e (area Γ) (area Δ) →
        ∀ q : OrbitSurface Γ,({A∈Caps Δ | e q∈A}).Infinite ↔ ({A∈Caps Γ | q∈A}).Infinite)
    (hB : MeasurableSet {p : SurfaceGroup×ℍ | {A∈Caps p.1 | projection p.1 p.2∈A}.Infinite})
    (hMeas : Measurable (fun Γ=>capMultiplicity Γ (Caps Γ) (root Γ)))
    (hMean : (∫⁻ Γ,capMultiplicity Γ (Caps Γ) (root Γ) ∂η)≠⊤) :
    ∀ᵐ Γ ∂η,∀ Y : Set (OrbitSurface Γ),area Γ Y≠0 →
      let A := {K∈Caps Γ | Y⊆K}
      A.Finite ∧ sSup ((area Γ) '' A)<⊤ := by
  classical
  let Z (Γ : SurfaceGroup) := {q | {A∈Caps Γ | q∈A}.Infinite}
  have hRoot : ∀ᵐ Γ ∂η,root Γ∉Z Γ := by
    filter_upwards [ae_lt_top hMeas hMean] with Γ hΓ
    intro hz
    have he : capMultiplicity Γ (Caps Γ) (root Γ)=⊤ := by
      rw [capMultiplicity,Set.encard_eq_top hz,ENat.toENNReal_top]
    rw [he] at hΓ
    exact lt_irrefl _ hΓ
  filter_upwards [actual_irs_equivariant_set_area_zero_of_root_null C η hη Z hCov hB hRoot] with Γ hΓ
  exact fun Y hY=>actual_finite_area_cap_anchor Γ (Caps Γ) (hFiniteArea Γ) hΓ Y hY

end WP.V5.Local.ConformalWitness.BadCapAnchor
