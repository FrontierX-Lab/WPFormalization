import Papers.WP.Proof.Local.CarrierIntegrability.Parts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Local.CarrierIntegrability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent
open WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.SupportCosets WP.V5.Local.FilledComponent
open WP.V5.Local.SupportEquivalence WP.V5.Local.TupleIntegral WP.V5.Local.SupportConjugation WP.V5.Local.CarrierPartition
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

/-- The actual SIGNED bounded-Borel spatial carrier-unfolding formula.
One genuine reference-presentation family is chosen before all R/j/tests.
Absolute integrability/summability is DERIVED from the original finite-area
source and the proved uniform primitive-window cap, not assumed. Complete
Href covers are allowed infinite area. This is not a WP moduli formula or
the stronger intrinsic-area/perimeter rooted-fiber estimate. -/
theorem exists_signed_physical_carrier_unfolding (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (h : DeckRegularity B.surface) (SP : SupportingPieceClassics B hc)
    (l : SL2Lift (sourceDeck B.surface)) (FH : FixedFrameHaarGeometry) :
    ∃ (W : CarrierImage B hc SP → Finset PSL2)
      (E : ∀ Y : CarrierImage B hc SP, WordRootFamily (sourceGroup B.surface h) (W Y))
      (s : ∀ Y : CarrierImage B hc SP, SupportCluster B hc h (W Y) (E Y)),
      (∀ Y, Y.val=filledInterior B hc h (W Y) (E Y) SP (s Y)) ∧
      ∀ (R : ℝ), 0≤R → ∀ (j : ℕ) (f : (Fin j → PSL2) → ℝ), Measurable f →
      ∀ (C : ℝ), (∀ a, |f a|≤C) →
      Summable (fun Y : CarrierImage B hc SP => ∫ fr, signedQuotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))
        R j (ambientSupportSubset B hc h (W Y) (E Y) SP (s Y) j)
        (local_support_conjugation_invariant B hc h (W Y) (E Y) SP (s Y) j) f fr
          ∂frameMeasure (subgroupSurface (sourceGroup B.surface h)
            (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))) ∧
      (∫ fr, signedQuotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f fr ∂frameMeasure (sourceGroup B.surface h))=
        ∑' Y : CarrierImage B hc SP, ∫ fr, signedQuotientTupleSum
          (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h (W Y) (E Y) SP (s Y)))
          R j (ambientSupportSubset B hc h (W Y) (E Y) SP (s Y) j)
          (local_support_conjugation_invariant B hc h (W Y) (E Y) SP (s Y) j) f fr
            ∂frameMeasure (subgroupSurface (sourceGroup B.surface h)
              (referenceStabilizer B hc h (W Y) (E Y) SP (s Y))) := by
  obtain ⟨W,E,s,hY,hFormula⟩ := exists_whole_physical_carrier_unfolding B hc h SP l FH
  refine ⟨W,E,s,hY,?_⟩
  intro R hR j f hf C hC
  let Gamma := sourceGroup B.surface h
  let S := nonannularPrimitiveTupleSubset B hc h SP j
  let hS := nonannularPrimitiveTupleSubset_invariant B hc h SP j
  let mu := frameMeasure Gamma
  let Gy (Y : CarrierImage B hc SP) :=
    subgroupSurface Gamma (referenceStabilizer B hc h (W Y) (E Y) SP (s Y))
  let Sy (Y : CarrierImage B hc SP) := ambientSupportSubset B hc h (W Y) (E Y) SP (s Y) j
  let hSy (Y : CarrierImage B hc SP) := local_support_conjugation_invariant B hc h (W Y) (E Y) SP (s Y) j
  let my (Y : CarrierImage B hc SP) := frameMeasure (Gy Y)
  let A (Y : CarrierImage B hc SP) := ∫⁻ fr,
    quotientTupleSum (Gy Y) R j (Sy Y) (hSy Y) (fun a => ENNReal.ofReal |f a|) fr ∂my Y
  let P (Y : CarrierImage B hc SP) := ∫⁻ fr,
    quotientTupleSum (Gy Y) R j (Sy Y) (hSy Y) (fun a => ENNReal.ofReal (f a)) fr ∂my Y
  let N (Y : CarrierImage B hc SP) := ∫⁻ fr,
    quotientTupleSum (Gy Y) R j (Sy Y) (hSy Y) (fun a => ENNReal.ofReal (-f a)) fr ∂my Y
  have hAbs : (∫⁻ fr, quotientTupleSum Gamma R j S hS (fun a => ENNReal.ofReal |f a|) fr ∂mu)≠⊤ :=
    (nonannular_absolute_integral_lt_top B hc h SP l R hR j f C hC).ne
  have hA : (∑' Y, A Y)≠⊤ := by
    rw [←hFormula R j _ hf.abs.ennreal_ofReal]
    exact hAbs
  have hPA (Y) : P Y≤A Y := lintegral_mono (quotientTupleSum_mono (Gy Y) R j (Sy Y) (hSy Y) _ _
    (fun a => ENNReal.ofReal_le_ofReal (le_abs_self (f a))))
  have hNA (Y) : N Y≤A Y := lintegral_mono (quotientTupleSum_mono (Gy Y) R j (Sy Y) (hSy Y) _ _
    (fun a => ENNReal.ofReal_le_ofReal (neg_le_abs (f a))))
  have hP : (∑' Y, P Y)≠⊤ := ne_top_of_le_ne_top hA (ENNReal.tsum_le_tsum hPA)
  have hN : (∑' Y, N Y)≠⊤ := ne_top_of_le_ne_top hA (ENNReal.tsum_le_tsum hNA)
  have hSp := ENNReal.summable_toReal hP
  have hSn := ENNReal.summable_toReal hN
  have hLocal (Y : CarrierImage B hc SP) :
      (∫ fr, signedQuotientTupleSum (Gy Y) R j (Sy Y) (hSy Y) f fr ∂my Y)=
        (P Y).toReal-(N Y).toReal :=
    (signed_integral_parts (Gy Y) R j (Sy Y) (hSy Y) f hf (my Y)
      (ENNReal.ne_top_of_tsum_ne_top hA Y)).2
  have hEq : (fun Y : CarrierImage B hc SP =>
      ∫ fr, signedQuotientTupleSum (Gy Y) R j (Sy Y) (hSy Y) f fr ∂my Y)=
        (fun Y => (P Y).toReal-(N Y).toReal) := funext hLocal
  refine ⟨?_,?_⟩
  · change Summable (fun Y => ∫ fr, signedQuotientTupleSum (Gy Y) R j (Sy Y) (hSy Y) f fr ∂my Y)
    rw [hEq]
    exact hSp.sub hSn
  · change (∫ fr, signedQuotientTupleSum Gamma R j S hS f fr ∂mu)=
      ∑' Y, ∫ fr, signedQuotientTupleSum (Gy Y) R j (Sy Y) (hSy Y) f fr ∂my Y
    rw [hEq,(signed_integral_parts Gamma R j S hS f hf mu hAbs).2]
    rw [hFormula R j (fun a => ENNReal.ofReal (f a)) hf.ennreal_ofReal,
      hFormula R j (fun a => ENNReal.ofReal (-f a)) hf.neg.ennreal_ofReal]
    change (∑' Y, P Y).toReal-(∑' Y, N Y).toReal=∑' Y, ((P Y).toReal-(N Y).toReal)
    rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hP),
      ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hN)]
    exact (hSp.tsum_sub hSn).symm

end WP.V5.Local.CarrierIntegrability
