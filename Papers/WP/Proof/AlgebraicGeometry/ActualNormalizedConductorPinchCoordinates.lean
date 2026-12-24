import Papers.WP.Proof.AlgebraicGeometry.ActualClopenRationalSectionReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedRationalOpenConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedOpenResidueNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedTwoAttachmentCoordinates

/-! The actual normalization sections restrict to the four original conductor residues through
one constant on the exceptional component and two evaluations on the retained part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X Y T : Scheme.{0}}
    (r : X ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X) [IsOpenImmersion f] (hf : IsClosed (Set.range f))
    [IsReduced Y] [ConnectedSpace ↥Y] [IsProper (f ≫ r)]
    (U : X.Opens) (hU : f ⁻¹ᵁ U = ⊤)
    (a : T ⟶ X) [Finite ↥T] [IsReduced T] [LocallyOfFiniteType (a ≫ r)]

private abbrev Y₀ := f ⁻¹ᵁ U
private abbrev C := actualClopenComplement f hf ⊓ U
private abbrev V := a ⁻¹ᵁ U
private abbrev branchIn := a.resLE U (V U a) le_rfl
private abbrev f₀ := f.resLE U (Y₀ f U) le_rfl
private abbrev f₁ := X.homOfLE (inf_le_right : C f hf U ≤ U)

variable (e : Fin 2 × Fin 2 ≃ (V U a).toScheme)
    (p₀ : Fin 2 → (Spec (CommRingCat.of K) ⟶ (Y₀ f U).toScheme))
    (p₁ : Fin 2 → (Spec (CommRingCat.of K) ⟶ (C f hf U).toScheme))
    (h₀ : ∀ j, p₀ j ≫ (Y₀ f U).ι ≫ f ≫ r = 𝟙 _)
    (h₁ : ∀ j, p₁ j ≫ (C f hf U).ι ≫ r = 𝟙 _)

private instance : Finite ↥(V U a).toScheme :=
  Finite.of_injective Subtype.val Subtype.val_injective

private abbrev t (k : Fin 2 × Fin 2) :=
  finiteReducedScheme_rationalPoint ((V U a).ι ≫ a ≫ r) (e k)

variable (he₀ : ∀ j, t r U a e (j, 0) ≫ branchIn U a = p₀ j ≫ f₀ f U)
    (he₁ : ∀ j, t r U a e (j, 1) ≫ branchIn U a = p₁ j ≫ f₁ f hf U)

/-- Sections of the full exceptional component contribute one ground constant. -/
def actualNormalizedConductorPinchCoordinates : Γ(X, U) ≃+* K × Γ(X, C f hf U) :=
  (actualClopenSectionRingProduct f hf U).trans
    (RingEquiv.prodCongr (actualProperConnectedOpenConstantsIso (f ≫ r) (Y₀ f U) hU)
      (RingEquiv.refl _))

/-- The retained residue is an evaluation of the actual section of the retained open. -/
def actualNormalizedConductorPinchEvaluation (j : Fin 2) :
    letI : Algebra K Γ(X, C f hf U) := (openGroundConstants r (C f hf U)).hom.toAlgebra
    Γ(X, C f hf U) →ₐ[K] K :=
  actualRationalOpenSectionEvaluationAlg r (C f hf U) (p₁ j) (h₁ j)

private abbrev N := actualNormalizedConductorPinchCoordinates r f hf U hU
private abbrev B := actualFiniteReducedOpenFourBranches (a ≫ r) (V U a) e
private abbrev ρ := actualNormalizedConductorPinchEvaluation r f hf U p₁ h₁

set_option maxHeartbeats 2600000 in
-- Use the actual composed branch points for both original restrictions.
include h₀ he₀ he₁ in
/-- Every original conductor residue of a normalized section is either the original exceptional
constant or evaluation at its original retained point. -/
theorem actualNormalizedConductorPinchCoordinates_restrict (z : Γ(X, U)) :
    B r U a e (a.app U z) =
      (((N r f hf U hU z).1, ρ r f hf U p₁ h₁ 0 (N r f hf U hU z).2),
      ((N r f hf U hU z).1, ρ r f hf U p₁ h₁ 1 (N r f hf U hU z).2)) := by
  have hLeft (j : Fin 2) :
      actualFiniteReducedOpenSectionRingProduct (a ≫ r) (V U a) (a.app U z) (e (j, 0)) =
        (N r f hf U hU z).1 := by
    have hz := actualFiniteReducedOpenSectionRingProduct_appLE (a ≫ r) a le_rfl (e (j, 0)) z
    rw [a.appLE_eq_app, he₀ j] at hz
    exact hz.trans ((actualClopenRationalSectionReadout_left f hf U (p₀ j) z).trans
      (actualProperConnectedOpenConstantsIso_apply (f ≫ r) (Y₀ f U) hU (p₀ j)
        (h₀ j) _))
  have hRight (j : Fin 2) :
      actualFiniteReducedOpenSectionRingProduct (a ≫ r) (V U a) (a.app U z) (e (j, 1)) =
        actualNormalizedConductorPinchEvaluation r f hf U p₁ h₁ j (N r f hf U hU z).2 := by
    have hz := actualFiniteReducedOpenSectionRingProduct_appLE (a ≫ r) a le_rfl (e (j, 1)) z
    rw [a.appLE_eq_app, he₁ j] at hz
    exact hz.trans (actualClopenRationalSectionReadout_right f hf U (p₁ j) z)
  rw [B, actualFiniteReducedOpenFourBranches_apply]
  exact Prod.ext (Prod.ext (hLeft 0) (hRight 0)) (Prod.ext (hLeft 1) (hRight 1))

end WP.AlgebraicGeometry.MarkedCurves
