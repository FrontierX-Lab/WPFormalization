import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.Objects
import Papers.WP.Proof.Local.RawRootedFibre.Objects

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairSigned
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.SignedRecords WP.V5.BoundedCodes
open WP.V5.Local.SupportConjugation WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition
open WP.V5.Local.CarrierIntegrability
open WP.V5.Stage1.CoherentLift WP.V5.RawFibre WP.V5.Local.TupleIntegral
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (SP:SupportingPieceClassics B hc)

/-- Same physical pair weight in NN notation, with one actual ordered
pair index. Its equality with the original double sum is proved below. -/
def physicalNNPairMass (R S:ℝ)(j k:ℕ)(f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞):ℝ≥0∞:=
  ∑'YZ:CarrierImage B hc SP×CarrierImage B hc SP,
    if Disjoint YZ.1.val YZ.2.val then
      physicalCarrierFibre B hc h SP R j f YZ.1*physicalCarrierFibre B hc h SP S k q YZ.2 else 0

theorem physical_pair_mass_eq_double (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞):
    physicalNNPairMass B hc h SP R S j k f q=
      ∑'Y:CarrierImage B hc SP,∑'Z:CarrierImage B hc SP,
        if Disjoint Y.val Z.val then physicalCarrierFibre B hc h SP R j f Y*
          physicalCarrierFibre B hc h SP S k q Z else 0:=by
  exact ENNReal.tsum_prod'

theorem physical_pair_mass_le_product (R S:ℝ)(j k:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞)(q:(Fin k→PSL2)→ℝ≥0∞):
    physicalNNPairMass B hc h SP R S j k f q≤
      (∑'Y:CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y)*
      (∑'Z:CarrierImage B hc SP,physicalCarrierFibre B hc h SP S k q Z):=by
  unfold physicalNNPairMass
  calc
    _≤∑'YZ:CarrierImage B hc SP×CarrierImage B hc SP,
      physicalCarrierFibre B hc h SP R j f YZ.1*physicalCarrierFibre B hc h SP S k q YZ.2:=by
        apply ENNReal.tsum_le_tsum
        intro YZ
        split_ifs
        · rfl
        · exact bot_le
    _=_:=by
      rw [ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left]
      exact ENNReal.tsum_mul_right

theorem physical_pair_mass_mono (R S:ℝ)(j k:ℕ)
    (f f':(Fin j→PSL2)→ℝ≥0∞)(q q':(Fin k→PSL2)→ℝ≥0∞)
    (hf:∀a,f a≤f' a)(hq:∀a,q a≤q' a):
    physicalNNPairMass B hc h SP R S j k f q≤physicalNNPairMass B hc h SP R S j k f' q':=by
  unfold physicalNNPairMass
  apply ENNReal.tsum_le_tsum
  intro YZ
  split_ifs
  · exact mul_le_mul'
      (lintegral_mono (quotientTupleSum_mono _ R j _ _ f f' hf))
      (lintegral_mono (quotientTupleSum_mono _ S k _ _ q q' hq))
  · rfl

/-- Actual absolute physical-pair mass is finite on every SAME source.
Both one-carrier absolute sums are proved by the existing original
signed-frame construction; no integrability field is supplied. -/
theorem physical_pair_absolute_mass_finite (l:SL2Lift (sourceDeck B.surface))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    physicalNNPairMass B hc h SP R S j k
      (fun a=>ENNReal.ofReal |extendWindowTest f.val a|)
      (fun a=>ENNReal.ofReal |extendWindowTest q.val a|)≠⊤:=by
  obtain ⟨C,hC,hfC⟩:=f.property.2
  obtain ⟨D,hD,hqD⟩:=q.property.2
  have h0:=physical_carrier_absolute_sum_finite B hc h l SP R hR j f.val f.property.1 C hC
    (fun a=>by simpa only [Real.norm_eq_abs] using hfC a)
  have h1:=physical_carrier_absolute_sum_finite B hc h l SP S hS k q.val q.property.1 D hD
    (fun a=>by simpa only [Real.norm_eq_abs] using hqD a)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top h0 h1)
    (physical_pair_mass_le_product B hc h SP R S j k _ _)

end WP.V5.Stage1.PairSigned
