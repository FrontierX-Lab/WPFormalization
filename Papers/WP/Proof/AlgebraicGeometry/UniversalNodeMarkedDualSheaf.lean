import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedDualLocalization
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! The actual quasi-coherent dual of the marked ideal on the original node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance sheafOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u*v)))

private abbrev A := OriginalRing u v
private abbrev D := MarkedNodeIdeal u v →ₗ[A u v] A u v
private abbrev AObject : CommRingCat := CommRingCat.of (A u v)
private def dualModule : ModuleCat (AObject u v) := ModuleCat.of (A u v) (D u v)

/-- The affine scheme module associated to the actual dual of the marking ideal. -/
def markedNodeDualSheaf : (Spec (AObject u v)).Modules := tilde (dualModule u v)

variable (r : A u v)

private abbrev PrincipalSections :=
  (modulesSpecToSheaf.obj (markedNodeDualSheaf u v)).presheaf.obj
    (op (PrimeSpectrum.basicOpen (R := AObject u v) r))

private def toPrincipalSections : D u v →ₗ[A u v] PrincipalSections u v r :=
  (tilde.toOpen (dualModule u v) (PrimeSpectrum.basicOpen (R := AObject u v) r)).hom

private instance :
    IsLocalizedModule (Submonoid.powers r) (toPrincipalSections u v r) := by
  change IsLocalizedModule.Away (r : AObject u v)
    (tilde.toOpen (dualModule u v) (PrimeSpectrum.basicOpen (R := AObject u v) r)).hom
  exact .of_linearEquiv (.powers r)
    (StructureSheaf.toOpenₗ (AObject u v) (dualModule u v) (PrimeSpectrum.basicOpen r))
    ((tilde.modulesSpecToSheafIso (dualModule u v)).app _).toLinearEquiv.symm

/-- The sections on every actual principal open are the duals of the localized
original ideal, through the stock associated-module sheaf. -/
def markedNodeDualSheaf_sectionsIso :
    PrincipalSections u v r ≃ₗ[A u v]
      (localizedMarkedNodeIdeal u v r →ₗ[Localization.Away r] Localization.Away r) :=
  (IsLocalizedModule.linearEquiv (Submonoid.powers r) (toPrincipalSections u v r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) (D u v))).trans
      ((markedNodeDualLocalizationIso u v r).restrictScalars (A u v))

/-- The original affine section restricts by applying the actual ring localization
to its original value on every original ideal element. -/
theorem markedNodeDualSheaf_sectionsIso_apply (F : D u v) (i : MarkedNodeIdeal u v) :
    markedNodeDualSheaf_sectionsIso u v r (toPrincipalSections u v r F)
      (markedNodeIdealLocalizationMap u v r i) =
        algebraMap (A u v) (Localization.Away r) (F i) := by
  change markedNodeDualLocalizationIso u v r
    (IsLocalizedModule.linearEquiv (Submonoid.powers r) (toPrincipalSections u v r)
      (LocalizedModule.mkLinearMap (Submonoid.powers r) (D u v))
      (toPrincipalSections u v r F)) (markedNodeIdealLocalizationMap u v r i) = _
  rw [IsLocalizedModule.linearEquiv_apply]
  exact markedNodeDualLocalizationIso_apply u v r F i

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
