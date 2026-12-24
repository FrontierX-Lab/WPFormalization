import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeMarkedIdealDual
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-! Restriction of the actual marked-node ideal dual to every principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type*} [CommRing B] (u v : B)

local instance localizationOriginalRingCommRing : CommRing (OriginalRing u v) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * v)))

private abbrev A := OriginalRing u v
private abbrev I := MarkedNodeIdeal u v
private abbrev D := I u v →ₗ[A u v] A u v

variable (r : A u v)

/-- The original section ideal on the actual principal open of its original node. -/
def localizedMarkedNodeIdeal :
    Submodule (Localization.Away r) (Localization.Away r) :=
  (I u v : Submodule (A u v) (A u v)).localized' (Localization.Away r)
    (Submonoid.powers r) (Algebra.linearMap (A u v) (Localization.Away r))

theorem localizedMarkedNodeIdeal_eq_map :
    localizedMarkedNodeIdeal u v r =
      ((I u v).map (algebraMap (A u v) (Localization.Away r)) :
        Submodule (Localization.Away r) (Localization.Away r)) := by
  rw [localizedMarkedNodeIdeal,Ideal.map,Ideal.span,Submodule.localized'_eq_span,Algebra.coe_linearMap]

/-- The canonical restriction of the original marked ideal on this principal open. -/
def markedNodeIdealLocalizationMap : I u v →ₗ[A u v] localizedMarkedNodeIdeal u v r :=
  (I u v : Submodule (A u v) (A u v)).toLocalized' (Localization.Away r)
    (Submonoid.powers r) (Algebra.linearMap (A u v) (Localization.Away r))

private instance :
    IsLocalizedModule (Submonoid.powers r) (markedNodeIdealLocalizationMap u v r) := by
  unfold markedNodeIdealLocalizationMap
  exact Submodule.isLocalizedModule (Localization.Away r) (Submonoid.powers r)
    (Algebra.linearMap (A u v) (Localization.Away r)) (I u v : Submodule (A u v) (A u v))

private def markedNodeDualLocalizationMap :
    D u v →ₗ[A u v] (localizedMarkedNodeIdeal u v r →ₗ[Localization.Away r] Localization.Away r) :=
  IsLocalizedModule.mapExtendScalars (Submonoid.powers r)
    (markedNodeIdealLocalizationMap u v r) (Algebra.linearMap (A u v) (Localization.Away r))
    (Localization.Away r)

private instance :
    IsLocalizedModule (Submonoid.powers r) (markedNodeDualLocalizationMap u v r) := by
  let : Module.FinitePresentation (A u v) (I u v) := markedNodeIdeal_finitePresentation u v
  unfold markedNodeDualLocalizationMap
  infer_instance

/-- The ordinary dual of the actual marked ideal commutes with restriction to
each actual principal open of the node. -/
def markedNodeDualLocalizationIso :
    LocalizedModule (Submonoid.powers r) (D u v) ≃ₗ[Localization.Away r]
      (localizedMarkedNodeIdeal u v r →ₗ[Localization.Away r] Localization.Away r) :=
  (IsLocalizedModule.linearEquiv (Submonoid.powers r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) (D u v))
    (markedNodeDualLocalizationMap u v r)).extendScalarsOfIsLocalization
      (Submonoid.powers r) (Localization.Away r)

/-- The comparison is the canonical map of actual evaluations. -/
theorem markedNodeDualLocalizationIso_apply (F : D u v) (i : I u v) :
    markedNodeDualLocalizationIso u v r
      (LocalizedModule.mkLinearMap (Submonoid.powers r) (D u v) F)
        (markedNodeIdealLocalizationMap u v r i) =
          algebraMap (A u v) (Localization.Away r) (F i) := by
  change IsLocalizedModule.linearEquiv (Submonoid.powers r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) (D u v))
    (markedNodeDualLocalizationMap u v r)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) (D u v) F)
      (markedNodeIdealLocalizationMap u v r i) = _
  rw [IsLocalizedModule.linearEquiv_apply]
  unfold markedNodeDualLocalizationMap
  rw [IsLocalizedModule.mapExtendScalars_apply_apply,IsLocalizedModule.map_apply]
  rfl

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
