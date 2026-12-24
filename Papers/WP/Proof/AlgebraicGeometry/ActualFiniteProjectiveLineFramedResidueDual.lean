import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteProjectiveLineFramedLocalizedBases
import Papers.WP.Proof.AlgebraicGeometry.ActualLaurentCechResidueDual

/-! The actual two-open difference of a rank-one sheaf on the original
finite flat source has a finite Laurent residue representation of its dual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace LaurentPolynomial Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.ProjectiveH1

variable {K : Type} [Field K] {X : Scheme.{0}}

private abbrev O (K : Type) [Field K] (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W (K : Type) [Field K] := (lineOverlap K).opensRange
private abbrev C (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) :=
  Γ(M, f ⁻¹ᵁ O K i)
private abbrev D (f : X ⟶ projectiveLine K) (M : X.Modules) :=
  Γ(M, f ⁻¹ᵁ W K)
private abbrev chartK (f : X ⟶ projectiveLine K) (M : X.Modules) (i : Bool) : Module K (C f M i) :=
  Module.compHom _ ((actualLineChartCoefficient f i).comp Polynomial.C)
private abbrev overlapK (f : X ⟶ projectiveLine K) (M : X.Modules) : Module K (D f M) :=
  Module.compHom _ ((actualLineOverlapCoefficient f).comp LaurentPolynomial.C)

set_option maxHeartbeats 1200000 in
-- The quotient compares the ranges of the actual section maps through the literal Laurent model.
/-- The dual of the true source difference cokernel is represented by the
finite Laurent residue vectors for its actual overlap transition. -/
theorem actualFiniteFlatProjectiveLine_framedModule_differenceResidueDual
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f] (M : X.Modules) [M.IsQuasicoherent]
    {ι : Type} (U : ι → X.Opens)
    (F : ∀ i, M.over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)))
    (hU : iSup U = ⊤) :
    letI := chartK f M false
    letI := chartK f M true
    letI := overlapK f M
    ∃ (n : ℕ) (g : (Fin n →₀ LaurentPolynomial K) ≃ₗ[LaurentPolynomial K]
        (Fin n →₀ LaurentPolynomial K)),
      Nonempty (actualLaurentCechResidueAnnihilator (actualFreeLaurentTransitionInCoefficients g)
        ≃ₗ[K] ((D f M ⧸ (actualFiniteProjectiveLine_framedModuleGroundDifference f M).range)
          →ₗ[K] K)) := by
  let : Module K (C f M false) := chartK f M false
  let : Module K (C f M true) := chartK f M true
  let : Module K (D f M) := overlapK f M
  obtain ⟨n, g, es, ed, hD⟩ :=
    actualFiniteFlatProjectiveLine_framedModule_laurentDifference f M U F hU
  let T := actualFreeLaurentTransitionInCoefficients g
  let δ := actualTwoOpenSupportedDifference {p : Fin n × ℤ | 0 ≤ p.2} {p : Fin n × ℤ | p.2 ≤ 0} T
  let μ := actualFiniteProjectiveLine_framedModuleGroundDifference f M
  have he : μ.range.map ed.toLinearMap = δ.range := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨es x, (hD x).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := es.surjective y
      exact ⟨μ x, ⟨x, rfl⟩, hD x⟩
  let E := Submodule.Quotient.equiv μ.range δ.range ed he
  exact ⟨n, g, ⟨(actualLaurentCechResidueDualEquiv T (actualFreeLaurentTransition_shifts g)).trans
    (LinearEquiv.arrowCongr E.symm (LinearEquiv.refl K K))⟩⟩

end WP.AlgebraicGeometry.ProjectiveH1
