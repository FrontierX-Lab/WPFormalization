import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenSectionEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants

/-! Every evaluation on the whole chosen proper connected component reads the
same original constant, independently of the original conductor point used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X] [ConnectedSpace ↥X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] (U : X.Opens) (hU : U = ⊤)

include hU in
private theorem openConstants_bijective : Function.Bijective (openGroundConstants q U) := by
  subst U
  have h : openGroundConstants q ⊤ = constants q := by
    rw [openGroundConstants, affineGroundConstants, WP.Geometry.GroundSections.constants]
    exact congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w) q.appLE_eq_app
  rw [h]
  exact actualProperConnectedReduced_groundConstants_bijective q

/-- The actual structure sections on the whole connected proper scheme are its ground field. -/
def actualProperConnectedOpenConstantsIso : Γ(X, U) ≃+* K :=
  (RingEquiv.ofBijective (openGroundConstants q U).hom (openConstants_bijective q U hU)).symm

/-- The original rational evaluation at every point gives the same structure constant. -/
theorem actualProperConnectedOpenConstantsIso_apply
    (p : Spec (CommRingCat.of K) ⟶ U.toScheme) (hp : p ≫ U.ι ≫ q = 𝟙 _) (r : Γ(X, U)) :
    actualRationalOpenSectionEvaluation U p r = actualProperConnectedOpenConstantsIso q U hU r := by
  obtain ⟨x, rfl⟩ := (openConstants_bijective q U hU).surjective r
  let E := RingEquiv.ofBijective (openGroundConstants q U).hom (openConstants_bijective q U hU)
  have hE : actualProperConnectedOpenConstantsIso q U hU (openGroundConstants q U x) = x :=
    E.symm_apply_apply x
  rw [hE]
  let _ : Algebra K Γ(X, U) := (openGroundConstants q U).hom.toAlgebra
  exact (actualRationalOpenSectionEvaluationAlg q U p hp).commutes x

end WP.AlgebraicGeometry.MarkedCurves
