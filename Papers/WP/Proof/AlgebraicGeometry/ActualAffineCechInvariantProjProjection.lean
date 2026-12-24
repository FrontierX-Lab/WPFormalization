import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantOverlapProj
import Papers.WP.Proof.AlgebraicGeometry.ActualInvariantGradedProjProjection

/-! The literal map to the recovered invariant Proj agrees on the
two actual affine coefficient extensions on the Čech overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Module.Flat R S]
    (D : Datum (R := R) (S := S) (A := A)) (G : ℕ → Submodule S A) [GradedAlgebra G]
    (hD : ∀ n ⦃a : A⦄, a ∈ G n →
      D.toDescent.coaction a ∈ ((G n).restrictScalars R).baseChange S)

local notation "I" => D.toDescent.invariantGrade G

/-- Both actual scalar-extension maps to the recovered invariant Proj
are induced by the same inclusion of original invariant coefficients. -/
theorem invariantOverlapProjIso_inv_projection
    (K : Type) [CommRing K] [Algebra R K] [Algebra S K] [IsScalarTower R S K] :
    let := D.toDescent.invariantGradedAlgebra G hD
    (invariantOverlapProjIso D G hD K).inv ≫ gradedProjScalarChange (S := K) I =
      gradedProjScalarChange (S := K) G ≫ D.toDescent.invariantProjProjection G hD := by
  let := D.toDescent.invariantGradedAlgebra G hD
  simp only [invariantOverlapProjIso, projectiveIsoOfDegreeAgreement]
  unfold gradedProjScalarChange AffineAlgebraDescentDatum.invariantProjProjection
  rw [← Proj.map_comp, ← Proj.map_comp]
  apply gradedProjMap_eq
  intro x
  change invariantOverlapEquiv D K ((1 : K) ⊗ₜ[R] x) = (1 : K) ⊗ₜ[S] (x : A)
  exact (AlgHom.congr_fun (invariantOverlapEquiv_toAlgHom D K) _).trans
    (invariantOverlapMap_tmul D K 1 x)

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "leftGrade" => (fun n => Submodule.baseChange Pair (G n))
local notation "rightGrade" => (fun n => Submodule.baseChange Pair₂ (G n))

/-- The actual two projections through the original overlap transition
coincide on the projective scheme of the recovered invariant algebra. -/
theorem invariantProjProjection_overlap
    (comparison : (Pair ⊗[S] A) ≃ₐ[R] (Pair₂ ⊗[S] A))
    (hT : D.transition = normalizedOverlapTransition comparison)
    (he : ∀ k : Pair, comparison (algebraMap Pair (Pair ⊗[S] A) k) =
      algebraMap Pair₂ (Pair₂ ⊗[S] A) (show Pair₂ from k))
    (hGrade : ∀ n x, comparison x ∈ rightGrade n ↔ x ∈ leftGrade n) :
    let := D.toDescent.invariantGradedAlgebra G hD
    let j := D.toDescent.invariantProjProjection G hD
    (projectiveIsoOfDegreeAgreement comparison.toRingEquiv hGrade).hom ≫
      gradedProjScalarChange (S := Pair₂) G ≫ j =
      gradedProjScalarChange (S := Pair) G ≫ j := by
  let := D.toDescent.invariantGradedAlgebra G hD
  dsimp only
  let e₁ := invariantOverlapProjIso D G hD Pair
  let e₂ := invariantOverlapProjIso D G hD Pair₂
  let f := projectiveIsoOfDegreeAgreement comparison.toRingEquiv hGrade
  let j := gradedProjScalarChange (S := Pair) I
  have h : e₁ ≪≫ f = e₂ := invariantOverlapProjIso_comp D G hD comparison hT he hGrade
  rw [← invariantOverlapProjIso_inv_projection D G hD Pair,
    ← invariantOverlapProjIso_inv_projection D G hD Pair₂]
  change f.hom ≫ e₂.inv ≫ j = e₁.inv ≫ j
  rw [← h, Iso.trans_inv]
  simpa only [Category.assoc] using f.hom_inv_id_assoc (e₁.inv ≫ j)

end WP.AlgebraicGeometry.AffineDescent.AffineCech
