import Papers.WP.Proof.Local.FunnelMover.Native
import Papers.WP.Proof.Local.NativeCoreDeck.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Local.FunnelMover
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportCosets
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL
open WP.V5.Local.SupportConjugation WP.V5.Local.FunnelConfinement
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- FULL R/2 confinement on the SAME ACTUAL reference core, primitive
subgroup/window/frame objects used by the spatial orbital formula. The
normal native cut witnesses are derived and fixed BEFORE all R/j/tuples
and frames. No component mover, noncommutation, primitive-root closure,
area bound, or desired statistical conclusion is an extra premise. -/
theorem exists_reference_full_support_confinement (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) :
    ∃ (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
      (hs : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l,
          InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
            (Ico 0 (Classes.length l.group c)))
      (hd : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c≠d →
          Disjoint (Classes.trace l.group c) (Classes.trace l.group d)),
      ∀ (R : ℝ), 0≤R → ∀ (j : ℕ)
        (a : PrimitiveDeckTuple (subgroupSurface (sourceGroup B.surface h)
          (referenceStabilizer B hc h W D SP s)) j) (fr : PSL2),
      wordHullFillsDomain (referenceNativeSurface B hc h W D SP l s hz hs hd)
        (fun i => (a.val i : PSL2)) →
      fr ∈ windowFrames (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) R j a →
      infDist (fr • UpperHalfPlane.I) (referenceNativeSurface B hc h W D SP l s hz hs hd).domain≤R/2 := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  obtain ⟨hz,hs,hd,_⟩ := exists_reference_native_source B hc h W D SP l s
  refine ⟨hz,hs,hd,?_⟩
  intro R hR j a fr hFull hWindow
  let N := referenceNativeSurface B hc h W D SP l s hz hs hd
  have hCoreN : N.domain=CoreCover.coreDomain (sourceDeck N) := by
    rw [reference_native_sourceDeck]
    exact reference_native_domain B hc h W D SP l s hz hs hd
  by_cases hx : fr • UpperHalfPlane.I ∈ N.domain
  · rw [infDist_zero_of_mem hx]
    exact div_nonneg hR (by norm_num)
  · have ha : ∀ i, (a.val i : PSL2) ∈ sourceDeck N := by
      intro i
      rw [reference_native_sourceDeck]
      exact (a.val i).property
    apply native_full_support_root_confinement l.group (source_lift_finite_area B.surface hc l)
      (fullCutSL B hc h W D SP l) hs hd (referencePoint B hc h W D SP s) hz
      (reference_native_regularity B hc h W D SP l s hz hs hd)
      hCoreN (fun i => (a.val i : PSL2)) ha hFull
      (fr • UpperHalfPlane.I) hx R
    intro i
    rw [displacement_frame_basepoint]
    exact hWindow i

end WP.V5.Local.FunnelMover
