import Papers.WP.Proof.Local.CoreEndsDictionary.Genus
import Papers.WP.Proof.Local.CoreSL.FullCutSpecs

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.CuspLabels
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FullWordCut WP.V5.Local.SupportCut
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.Local.CoreMarking WP.V5.Local.FilledComponent
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- Joint actual reference-end data with the REAL native-cut geometric genus.
Every cusp/boundary/geometry/stability condition is a CONCLUSION. This is not
an oriented marked-reference or FN-measure existence theorem. -/
theorem exists_reference_stable_end_type
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
    {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n) :
    ∃ (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
      (hs : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l,
          InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
            (Ico 0 (Classes.length l.group c)))
      (hd : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
          Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
      (k : ℕ)
      (Q : PeripheralSystem (subgroupSurface (sourceGroup B.surface h)
        (referenceStabilizer B hc h W D SP s)) (referenceCuspCount B hc h W D SP P s))
      (_bd : BoundarySystem (subgroupSurface (sourceGroup B.surface h)
        (referenceStabilizer B hc h W D SP s)) k),
      WP.Stable (referenceNativeGenus B hc h W D SP l s hz hs hd)
        (referenceCuspCount B hc h W D SP P s+k) ∧
      k ≤ 2*(fullCutClasses B hc h W D SP).card ∧
      ∀ i, ∃ g : Deck (sourceGroup B.surface h), (Q.generator i : PSL2)=
        (g : PSL2)*(P.generator (referenceCuspIndex B hc h W D SP P s i).val : PSL2)*(g : PSL2)⁻¹ := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  have hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l) := by
    rw [fullCutOpen_eq]
    exact liftedInterior_subset_cutOpen B hc h W D SP s (referencePoint_mem B hc h W D SP s)
  let hs := fullCutSL_simple B hc h W D SP l
  let hd := fullCutSL_disjoint B hc h W D SP l
  obtain ⟨k,⟨bd⟩,hk⟩ := exists_reference_boundarySystem B hc h W D SP l s
  obtain ⟨Q,hQ⟩ := exists_reference_peripheral B hc h W D SP P s
  exact ⟨hz,hs,hd,k,Q,bd,referenceNativeGenus_stable B hc h W D SP l s hz hs hd P bd,hk,hQ⟩

end WP.V5.Local.CoreEndsDictionary
