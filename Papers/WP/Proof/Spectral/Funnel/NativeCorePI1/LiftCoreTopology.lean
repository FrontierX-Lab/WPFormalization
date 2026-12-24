import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLTrace
import Papers.WP.Proof.Geometry.ActualCorePI1.Naturality

/-! The literal coherent SL lift identifies the SAME actual closed core
subspaces. No numerical type or core homeomorphism is a new premise. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.NativeCorePI1Proof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Spectral.QuotientConjugacyProof
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Task2.CriticalMoving.Joint

lemma lift_core_invariant (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) :
    Invariant l.group (CoreCover.coreDomain Gamma.val.group) := by
  intro a z hz
  change (a : SL(2,ℝ)) • z∈CoreCover.coreDomain Gamma.val.group
  rw [←lift_action Gamma l a z]
  exact coreDomain_deck_invariant Gamma (l.equivalence a) z hz

lemma lift_core_preimage (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) :
    (liftHomeomorph Gamma l) ⁻¹' convexCoreRegion Gamma=
      imageDomain l.group (CoreCover.coreDomain Gamma.val.group) := by
  ext q
  obtain ⟨z,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
  change projection Gamma z∈convexCoreRegion Gamma ↔
    WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z∈
      imageDomain l.group (CoreCover.coreDomain Gamma.val.group)
  change z∈projection Gamma ⁻¹' convexCoreRegion Gamma ↔
    z∈WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ⁻¹'
      imageDomain l.group (CoreCover.coreDomain Gamma.val.group)
  rw [preimage_convexCoreRegion,preimage_imageDomain l.group _ (lift_core_invariant Gamma l)]

def liftCoreHomeomorph (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group) :
    Space l.group (CoreCover.coreDomain Gamma.val.group) ≃ₜ CorePoint Gamma :=
  (liftHomeomorph Gamma l).sets (lift_core_preimage Gamma l).symm

@[simp] lemma liftCoreHomeomorph_val (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (q : Space l.group (CoreCover.coreDomain Gamma.val.group)) :
    (liftCoreHomeomorph Gamma l q).val=liftHomeomorph Gamma l q.val := rfl

/-- The actual PSL closed core is simply the same subspace transported by the
actual one-conjugator quotient map; no second selected core is supplied. -/
def conjugateCoreHomeomorph (Gamma Lambda : SurfaceGroup) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    CorePoint Gamma ≃ₜ CorePoint Lambda where
  toEquiv := conjugateCoreEquiv Gamma Lambda C hC
  continuous_toFun := ((continuous_conjugatePoint Gamma Lambda C hC).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_conjugatePoint Lambda Gamma C⁻¹
    (conjugate_map_inverse Gamma Lambda C hC)).comp continuous_subtype_val).subtype_mk _

end WP.V5.Spectral.NativeCorePI1Proof
