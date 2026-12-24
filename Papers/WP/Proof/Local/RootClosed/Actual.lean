import Papers.WP.Proof.Local.RootClosed.Primitive
import Papers.WP.Proof.Local.RootClosed.Normalizer

/-! The generic proved component facts are now applied to the literal
actual filled-lift stabilizer. No native intrinsic-Q deck identification or
orientation-preserving lift is silently asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.RootClosed
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FullWordCut WP.V5.Local.FilledComponent
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem lifted_filled_stabilizer_root_closed (s : SupportCluster B hc h W D) (z : ℍ)
    (hz : z ∈ liftedInterior B hc h W D P s) (a : Deck (sourceGroup B.surface h))
    (m : ℕ) (hm : 0 < m) (hp : a^m ∈ liftedSupportStabilizer B hc h W D P s z) :
    a ∈ liftedSupportStabilizer B hc h W D P s z := by
  have hzC := liftedInterior_subset_cutOpen B hc h W D P s hz
  let c : Vertex (sourceGroup B.surface h) (fullCutAxes B hc h W D P) := ConnectedComponents.mk ⟨z,hzC⟩
  have hzR : z ∈ componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c := ⟨hzC,rfl⟩
  have hR : componentRegion (sourceGroup B.surface h) (fullCutAxes B hc h W D P) c =
      connectedComponentIn (liftedInterior B hc h W D P s) z := by
    apply Subset.antisymm
    · exact (componentRegion_preconnected _ _ c).subset_connectedComponentIn hzR
        (component_meeting_support_subset B hc h W D P c s ⟨z,hzR,hz⟩)
    · have hsub := connectedComponentIn_mono z (liftedInterior_subset_cutOpen B hc h W D P s)
      rwa [← CutTree.componentRegion_eq_componentIn _ _ c ⟨z,hzC⟩ rfl] at hsub
  have hS := componentStabilizer_eq_liftedSupportStabilizer B hc h W D P c s z hR
  rw [← hS] at hp ⊢
  exact componentStabilizer_root_closed _ _ (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P) c a m hm hp

theorem lifted_filled_primitive_iff_ambient_psl (s : SupportCluster B hc h W D) (z : ℍ)
    (hz : z ∈ liftedInterior B hc h W D P s) (a : liftedSupportStabilizer B hc h W D P s z) :
    Primitive a ↔ IsPrimitiveIn (sourceGroup B.surface h).val.group
      ((a : Deck (sourceGroup B.surface h)) : PSL2) :=
  (primitive_in_root_closed_subgroup _ _
    (fun b m hm => lifted_filled_stabilizer_root_closed B hc h W D P s z hz b m hm) a).trans
    (native_primitive_iff_psl _ _)

end WP.V5.Local.RootClosed
