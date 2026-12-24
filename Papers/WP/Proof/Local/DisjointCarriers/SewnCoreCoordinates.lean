import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea
import Papers.WP.Proof.Local.FiniteCutCoreDictionary.Coordinates

/-! An oriented deck conjugacy identifies the actual intrinsic cut metric
and full area with the prescribed marked child. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Spectral.QuotientConjugacyProof

/-- Keep the same physical bordered quotient and use the conjugate
prescribed holonomy. The metric, projection and area all use one
orientation-preserving coordinate. -/
def CoreCoordinateRealization.preconjugate {S : QuotientSurface.{u}} {Γ Λ : SurfaceGroup}
    (R : CoreCoordinateRealization S Λ) (hΓ : QuotientGeometrySpecification Γ) (C : PSL2)
    (hC : Γ.val.group.map (MulAut.conj C).toMonoidHom = Λ.val.group) :
    CoreCoordinateRealization S Γ where
  geometry := hΓ
  core_measurable := measurableSet_convexCoreRegion Γ
  coordinate := R.coordinate * C
  group_eq := by
    have he : (MulAut.conj R.coordinate).toMonoidHom.comp (MulAut.conj C).toMonoidHom =
        (MulAut.conj (R.coordinate * C)).toMonoidHom := by
      ext a
      change R.coordinate * (C * a * C⁻¹) * R.coordinate⁻¹ =
        (R.coordinate * C) * a * (R.coordinate * C)⁻¹
      group
    have hGroup : Λ.val.group.map (MulAut.conj R.coordinate).toMonoidHom =
        Γ.val.group.map (MulAut.conj (R.coordinate * C)).toMonoidHom := by
      rw [← hC, Subgroup.map_map, he]
    exact R.group_eq.trans (congrArg (fun G : Subgroup PSL2 => G.map pslToIsometryHom) hGroup)
  domain_eq := by
    rw [R.domain_eq, conjugate_coreDomain Γ Λ C hC, image_image]
    exact image_congr (fun z _ => (mul_smul _ _ z).symm)
  point := (conjugateCoreEquiv Γ Λ C hC).trans R.point
  point_isometry := by
    let := metricSpaceFromSpecification Γ hΓ
    let := metricSpaceFromSpecification Λ R.geometry
    exact R.point_isometry.comp (conjugateCoreIsometry Γ Λ C hC hΓ R.geometry).isometry
  point_projection z hz := by
    have hCz : C • z ∈ CoreCover.coreDomain Λ.val.group := by
      rw [conjugate_coreDomain Γ Λ C hC]
      exact ⟨z, hz, rfl⟩
    change R.point (conjugateCoreEquiv Γ Λ C hC ⟨projection Γ z, ⟨z, hz, rfl⟩⟩) = _
    have he : conjugateCoreEquiv Γ Λ C hC ⟨projection Γ z, ⟨z, hz, rfl⟩⟩ =
        ⟨projection Λ (C • z), ⟨C • z, hCz, rfl⟩⟩ := rfl
    rw [he, R.point_projection _ hCz, mul_smul]
  area_preserving := R.area_preserving.comp (conjugateCore_measurePreserving Γ Λ C hC hΓ R.geometry)

end WP.V5.Local.BorderedSource

namespace WP.V5.Stage1.DisjointCarriers

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.CutCoreDictionary
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance sewnCutLiftDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance sewnCutLiftFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- The genuine native cut gets the complete prescribed core coordinate
dictionary from its actual oriented chamber stabilizer. -/
def actual_sewn_cut_core_coordinates
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ a ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
      (Ico 0 (Classes.length l.group a)))
    (hd : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
    (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (Γ : SurfaceGroup) (m : SL2Lift (Deck Γ)) (C : PSL2)
    (hC : Γ.val.group.map (MulAut.conj C).toMonoidHom =
      (cutSurface (sourceGroup B.surface h) l F z).val.group) :
    CoreCoordinateRealization
      (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz) Γ :=
  (nativeCutCoreCoordinates B hc h l F hs hd z hz).preconjugate
    (quotientGeometrySpecification_of_lift Γ m) C hC

end WP.V5.Stage1.DisjointCarriers
