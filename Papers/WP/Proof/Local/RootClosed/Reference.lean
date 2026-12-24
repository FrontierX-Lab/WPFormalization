import Papers.WP.Proof.Local.RootClosed.Actual
import Papers.WP.Proof.Local.SupportCosets.Orbit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.RootClosed
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FullWordCut WP.V5.Local.FilledComponent WP.V5.Local.SupportCosets
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (W : Finset PSL2)
  (D : WordRootFamily (sourceGroup B.surface h) W) (P : SupportingPieceClassics B hc)

theorem reference_stabilizer_root_closed (s : SupportCluster B hc h W D)
    (a : Deck (sourceGroup B.surface h)) (m : ℕ) (hm : 0 < m)
    (hp : a^m ∈ referenceStabilizer B hc h W D P s) : a ∈ referenceStabilizer B hc h W D P s :=
  lifted_filled_stabilizer_root_closed B hc h W D P s (referencePoint B hc h W D P s)
    (referencePoint_mem B hc h W D P s) a m hm hp

theorem reference_primitive_iff_ambient_psl (s : SupportCluster B hc h W D)
    (a : referenceStabilizer B hc h W D P s) :
    Primitive a ↔ IsPrimitiveIn (sourceGroup B.surface h).val.group
      ((a : Deck (sourceGroup B.surface h)) : PSL2) :=
  lifted_filled_primitive_iff_ambient_psl B hc h W D P s (referencePoint B hc h W D P s)
    (referencePoint_mem B hc h W D P s) a

theorem reference_normalizer_eq (s : SupportCluster B hc h W D)
    (hn : ¬IsCyclic (referenceStabilizer B hc h W D P s)) :
    Subgroup.normalizer (referenceStabilizer B hc h W D P s) = referenceStabilizer B hc h W D P s := by
  have hCut := liftedInterior_subset_cutOpen B hc h W D P s (referencePoint_mem B hc h W D P s)
  have he := referenceStabilizer_eq_cut B hc h W D P s hCut
  rw [he] at hn ⊢
  exact noncyclic_component_normalizer_eq _ _ (WP.V5.Local.CutSimplicity.fullCut_isSimple B hc h W D P) _ hn

end WP.V5.Local.RootClosed
