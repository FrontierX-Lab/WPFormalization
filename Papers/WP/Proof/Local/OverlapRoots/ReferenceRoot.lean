import Papers.WP.Proof.Local.OverlapUnion.RelativeRoot
import Papers.WP.Proof.Local.SupportEquivalence.Reverse
import Papers.WP.Proof.Local.NativeCoreDeck.Geometry

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.OverlapRoots
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding WP.V5.Local.FullWordCut
open WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- Fullness is DERIVED on the same actual cluster's true native core;
no native-fullness or own root bound is added as an assumption. -/
theorem actual_cluster_tuple_root_confined_to_own_core
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) {j : ℕ} (a : Fin j → PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h (shortBasedWords a) D)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords a) D SP s))
    (x : ℍ) (R : ℝ) (hR : 0 ≤ R) (hWindow : ∀ i, dist x (a i • x) ≤ R) :
    infDist x (CoreCover.coreDomain (subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords a) D SP s))) ≤ R/2 := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  obtain ⟨hz,hs,hd,hDeck,hReg,hDomain⟩ :=
    exists_reference_native_source B hc h (shortBasedWords a) D SP l s
  have hFull := WP.V5.Local.SupportEquivalence.ambient_cluster_support_implies_native_full
    B hc h (shortBasedWords a) D SP l s hz hs hd a ha D s rfl
  have haN : ∀ i, a i ∈ sourceDeck
      (referenceNativeSurface B hc h (shortBasedWords a) D SP l s hz hs hd) := by
    intro i
    rw [hDeck]
    exact ha i
  have hCore : (referenceNativeSurface B hc h (shortBasedWords a) D SP l s hz hs hd).domain =
      CoreCover.coreDomain (sourceDeck
        (referenceNativeSurface B hc h (shortBasedWords a) D SP l s hz hs hd)) := by
    rw [hDeck]
    exact hDomain
  exact WP.V5.Stage1.OverlapUnion.native_full_tuple_root_confined_in_larger_core
    l.group (source_lift_finite_area B.surface hc l)
    (fullCutSL B hc h (shortBasedWords a) D SP l) hs hd
    (referencePoint B hc h (shortBasedWords a) D SP s) hz hReg hCore a haN hFull
    _ hDeck.le x R hR hWindow

/-- The same bound in the literal closed reference lift of the original
physical supporting region; this is the actual core, not a guessed model. -/
theorem actual_cluster_tuple_root_confined_to_own_lift
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) {j : ℕ} (a : Fin j → PSL2)
    (D : WordRootFamily (sourceGroup B.surface h) (shortBasedWords a))
    (SP : SupportingPieceClassics B hc) (s : SupportCluster B hc h (shortBasedWords a) D)
    (ha : ∀ i, a i ∈ subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords a) D SP s))
    (x : ℍ) (R : ℝ) (hR : 0 ≤ R) (hWindow : ∀ i, dist x (a i • x) ≤ R) :
    infDist x (closure (referenceLift B hc h (shortBasedWords a) D SP s)) ≤ R/2 := by
  have he : CoreCover.coreDomain (subgroupPSL (sourceGroup B.surface h)
      (referenceStabilizer B hc h (shortBasedWords a) D SP s)) =
      closure (referenceLift B hc h (shortBasedWords a) D SP s) := by
    rw [←reference_core_eq B hc h (shortBasedWords a) D SP l s]
    exact reference_domain_eq B hc h (shortBasedWords a) D SP l s
  rw [←he]
  exact actual_cluster_tuple_root_confined_to_own_core B hc h l a D SP s ha x R hR hWindow

end WP.V5.Stage1.OverlapRoots
