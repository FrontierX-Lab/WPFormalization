import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectionReciprocalCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineResidueJetPrescription

/-! Prescribe actual jets on the original finite chart of a nodal curve,
while preserving both that chart and finiteness of the projective map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.Prestable WP.Geometry.GroundSections
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X]

private abbrev chart (i : Bool) := (linePolynomialChart K i).opensRange

set_option maxHeartbeats 1800000 in
-- The genuine chart equations carry the original section-ring algebra structures.
/-- The coordinate of an actual finite projection of a nodal curve can
realize arbitrary finite jets at distinct points of its original finite
chart. The projection remains finite with exactly that chart. -/
theorem exists_actualNodalFiniteProjection_prescribedAffineJets {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus)
    (f : X ⟶ projectiveLine K) [IsFinite f]
    (hMeets : ∀ Z ∈ irreducibleComponents X, ∃ x ∈ Z, ∃ y ∈ Z,
      x ∈ f ⁻¹ᵁ chart (K := K) true ∧ y ∉ f ⁻¹ᵁ chart (K := K) true)
    {I : Type} [Finite I] :
    let V := f ⁻¹ᵁ chart (K := K) true
    letI := actualOpenGroundAlgebra q V
    ∀ (ε : I → (Γ(X, V) →ₐ[K] K))
      (_ : Function.Injective (fun i => RingHom.ker (ε i).toRingHom))
      (m : I → ℕ) (a : I → Γ(X, V)),
      ∃ (E : X ⟶ projectiveLine K) (β : Γ(X, V)),
        E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ E ⁻¹ᵁ chart (K := K) true = V ∧
        V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv β) ≫ linePolynomialChart K true ∧
        ∀ i, β - a i ∈ RingHom.ker (ε i).toRingHom ^ m i := by
  let U := f ⁻¹ᵁ chart (K := K) false
  let V := f ⁻¹ᵁ chart (K := K) true
  let t := f.app (chart (K := K) false) (linePositivePowerChartCoordinate K false)
  let z := f.app (chart (K := K) true) (linePositivePowerChartCoordinate K true)
  let : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  dsimp only
  intro ε hε m a
  have hU : IsAffineOpen U := (isAffineOpen_opensRange (linePolynomialChart K false)).preimage f
  obtain ⟨hCover, hBasic, hInv⟩ := actualFiniteProjection_reciprocalCoordinates f
  obtain ⟨b, P, hMonic, hJets⟩ := actualAffinePrescribeResidueJets_addMonicPowers ε hε m a z
  obtain ⟨d, hd⟩ := exists_actualReciprocalMonicPolePerturbation q U V hU hCover t hBasic z b
    hInv P hMonic
  obtain ⟨A, g, hCov, hg, hRec⟩ := hd d le_rfl
  let β := b + aeval z (Polynomial.X ^ d * P)
  obtain ⟨E, hE, hEV, hChart, -⟩ :=
    exists_actualReciprocalProjectiveLineMap_withChart q A V g β hCov hg hRec
  have hFinite : IsFinite E :=
    actualNodalCurve_finite_of_chart_meets_components q F E hE V hEV hMeets
  exact ⟨E, β, hE, hFinite, hEV, hChart, hJets d⟩

end WP.AlgebraicGeometry.MarkedCurves
