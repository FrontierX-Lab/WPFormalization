import Papers.WP.Proof.Local.PhysicalReindex.Integral
import Papers.WP.Proof.Local.NativeCoreDeck.Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Local.PhysicalReindex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEquivalence WP.V5.Local.TupleIntegral WP.V5.Local.SupportConjugation
open WP.V5.Local.NativeCoreDeck WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

/-- ONE actual native finite core, with its ordinary cut witnesses DERIVED
in the conclusion, realizes the whole fixed-support spatial orbital formula
for EVERY radius, arity and nonnegative Borel full-frame test. Its complete
Href cover may have infinite area. The RHS is the literal original B∪B²
full-core hull condition, geometrically identified with ambient support by
the already proved two-way comparison. No WP moduli integration is claimed. -/
theorem exists_native_support_orbital_formula (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)
    (SP : SupportingPieceClassics B hc) (l : SL2Lift (sourceDeck B.surface))
    (s : SupportCluster B hc h W D) (FH : FixedFrameHaarGeometry) :
    ∃ (hz : referencePoint B hc h W D SP s ∈ FiniteCut.cutOpen l.group (fullCutSL B hc h W D SP l))
      (hs : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l,
          InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
            (Ico 0 (Classes.length l.group c)))
      (hd : let := source_lift_free B.surface l
        ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l, c ≠ d →
          Disjoint (Classes.trace l.group c) (Classes.trace l.group d)),
      ∀ (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞), Measurable f →
      (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
        (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
        (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f fr
          ∂frameMeasure (sourceGroup B.surface h))=
        ∫⁻ x in frameFundamentalSet
          (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)),
          tupleSum (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
            R j (relativeCoreSubset (referenceNativeSurface B hc h W D SP l s hz hs hd)
              (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) j) f x
            ∂modelFrameHaar := by
  obtain ⟨hz,hs,hd,_⟩ := exists_reference_native_source B hc h W D SP l s
  refine ⟨hz,hs,hd,?_⟩
  intro R j f hf
  calc
    _ = ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
        R j (ambientSupportSubset B hc h W D SP s j)
        (local_support_conjugation_invariant B hc h W D SP s j) f fr
          ∂frameMeasure (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)) :=
      physical_support_orbital_integral B hc h W D SP l s FH R j f hf
    _ = _ := by
      rw [frameMeasure_eq_restricted_modelHaar,lintegral_map
        (measurable_quotientTupleSum _ R j _ (local_support_conjugation_invariant B hc h W D SP s j) f hf)
        (continuous_frameProjection _).measurable]
      change (∫⁻ x in frameFundamentalSet
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)),
        tupleSum _ R j (ambientSupportSubset B hc h W D SP s j) f x ∂modelFrameHaar)=_
      rw [ambientSupportSubset_eq_relativeCoreSubset B hc h W D SP l s hz hs hd j]

end WP.V5.Local.PhysicalReindex
