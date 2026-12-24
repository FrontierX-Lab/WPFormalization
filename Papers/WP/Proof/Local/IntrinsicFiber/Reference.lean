import Papers.WP.Proof.Local.IntrinsicFiber.RealBound
import Papers.WP.Proof.Local.CoreSL.ReferenceBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal Pointwise BigOperators
namespace WP.V5.Local.IntrinsicFiber
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportCosets
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL
open WP.V5.Local.SupportConjugation WP.V5.Local.CoreMarking WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.CoherentLift WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- The intrinsic rooted-fiber bound on the SAME actual B/Href/native core
and actual complete frame quotient used by the spatial orbital identity.
Normal cut witnesses AND the complete true formal-boundary system are
CONSTRUCTED, not supplied. M_R precedes every source/carrier/order/test.
The only new external input is Root-approved ordinary native tube area;
no own bound/count/confinement/MI conclusion is moved into a field. -/
theorem uniform_reference_real_intrinsic_fiber_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
      (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
      (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D),
    ∃ (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
      (hs : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l,
          InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
            (Ico 0 (Classes.length l.group c)))
      (hd : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c≠d →
          Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
      (k : ℕ) (beta : BoundarySystem
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) k),
      ∀ (j : ℕ) (f : (Fin j → PSL2) → ℝ), Measurable f → ∀ (C : ℝ), (∀ a, |f a|≤C) →
      |∫ fr, signedQuotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) R j
        (relativeCoreSubset (referenceNativeSurface B hc h W D SP l s hz hs hd)
          (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) j)
        (relativeCoreSubset_invariant (referenceNativeSurface B hc h W D SP l s hz hs hd)
          (reference_native_regularity B hc h W D SP l s hz hs hd)
          (by rw [reference_native_sourceDeck]; exact reference_native_domain B hc h W D SP l s hz hs hd)
          (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
          (reference_native_sourceDeck B hc h W D SP l s hz hs hd) j) f fr
        ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))|≤
        (M : ℝ)^j*C*(((referenceNativeSurface B hc h W D SP l s hz hs hd).area univ).toReal+
          (∑ i : Fin k, beta.lengths i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := uniform_native_real_intrinsic_fiber_bound R hR
  refine ⟨M,?_⟩
  intro B hc h W D SP l s
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  obtain ⟨hz,hs,hd,_⟩ := exists_reference_native_source B hc h W D SP l s
  obtain ⟨k,hBeta,_⟩ := exists_reference_boundarySystem B hc h W D SP l s
  obtain ⟨beta⟩ := hBeta
  refine ⟨hz,hs,hd,k,beta,?_⟩
  intro j f hf C hC
  have hCoreN : (referenceNativeSurface B hc h W D SP l s hz hs hd).domain=
      CoreCover.coreDomain (sourceDeck (referenceNativeSurface B hc h W D SP l s hz hs hd)) := by
    rw [reference_native_sourceDeck]
    exact reference_native_domain B hc h W D SP l s hz hs hd
  exact hM l.group (source_lift_finite_area B.surface hc l) (fullCutSL B hc h W D SP l)
    hs hd (referencePoint B hc h W D SP s) hz
    (reference_native_regularity B hc h W D SP l s hz hs hd)
    hCoreN
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (reference_native_sourceDeck B hc h W D SP l s hz hs hd) k beta j f hf C hC

end WP.V5.Local.IntrinsicFiber
