import Mathlib.AlgebraicGeometry.AffineScheme
import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionOfEquiv
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeOriginCompletion

/-! The completed structure-sheaf stalk at the actual affine node origin. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry AdicCompletion IsLocalRing WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite

namespace WP.AlgebraicGeometry

variable (K : Type*) [Field K]

local instance relativeSplitNodeSchemeOriginCommRing (K : Type*) [Field K] :
    CommRing (CoordinateRing K) := Ideal.Quotient.commRing (nodeIdeal K)

private abbrev affineNodeSchemeOriginStalk : CommRingCat :=
  (Spec (CommRingCat.of (CoordinateRing K))).presheaf.stalk (nodeOrigin K)

local notation "A" => CoordinateRing K
local notation "Q" => SplitNodeOriginLocalRing K
local notation "T" => affineNodeSchemeOriginStalk K
local notation "Qc" => AdicCompletion (maximalIdeal Q) Q
local notation "Tc" => AdicCompletion (maximalIdeal T) T
local notation "N" => SplitNodeFormalRing K
local notation "xyIdeal" => Ideal.span ({MvPowerSeries.X 0 * MvPowerSeries.X 1} : Set (MvPowerSeries (Fin 2) K))

local instance affineNodeSchemeOriginStalkAlgebra : Algebra A T :=
  (StructureSheaf.toStalk A (nodeOrigin K)).hom.toAlgebra

/-- The structure-sheaf stalk at the original affine node origin is its canonical localization. -/
def affineNodeOriginLocalStalkEquiv : Q ≃ₐ[A] T := by
  change Q ≃ₐ[A] ((AlgebraicGeometry.Spec.structureSheaf A).presheaf.stalk (nodeOrigin K))
  exact IsLocalization.algEquiv (nodeOrigin K).asIdeal.primeCompl Q _

/-- The actual structure-sheaf stalk at the original node origin has completed local ring `K[[x,y]]/(xy)` with its original coordinates. -/
theorem affineNodeSchemeOriginCompletion_presentation :
    letI : Algebra K Tc := ((algebraMap T Tc).comp ((algebraMap A T).comp (algebraMap K A))).toAlgebra
    ∃ e : N ≃ₐ[K] Tc, e (Ideal.Quotient.mk xyIdeal (MvPowerSeries.X 0)) =
        algebraMap T Tc (algebraMap A T (xClass K)) ∧
      e (Ideal.Quotient.mk xyIdeal (MvPowerSeries.X 1)) = algebraMap T Tc (algebraMap A T (yClass K)) := by
  let : Algebra K Qc := ((algebraMap Q Qc).comp ((algebraMap A Q).comp (algebraMap K A))).toAlgebra
  let : Algebra K Tc := ((algebraMap T Tc).comp ((algebraMap A T).comp (algebraMap K A))).toAlgebra
  let q := affineNodeOriginLocalStalkEquiv K
  let : IsNoetherianRing T := isNoetherianRing_of_surjective Q T q.toRingHom q.surjective
  let E : Qc ≃+* Tc := localCompletionEquivOfRingEquiv q.toRingEquiv
  have hCoef (a : A) : E (algebraMap Q Qc (algebraMap A Q a)) = algebraMap T Tc (algebraMap A T a) := by
    rw [show E = localCompletionEquivOfRingEquiv q.toRingEquiv from rfl, localCompletionEquivOfRingEquiv_coefficient]
    exact congrArg (algebraMap T Tc) (q.commutes a)
  let Eₐ : Qc ≃ₐ[K] Tc := { __ := E, commutes' := fun a => hCoef (algebraMap K A a) }
  obtain ⟨e, hx, hy⟩ := affineNodeOriginCompletion_presentation K
  refine ⟨e.trans Eₐ, ?_, ?_⟩
  · rw [AlgEquiv.trans_apply, hx]
    exact hCoef (xClass K)
  · rw [AlgEquiv.trans_apply, hy]
    exact hCoef (yClass K)

end WP.AlgebraicGeometry
