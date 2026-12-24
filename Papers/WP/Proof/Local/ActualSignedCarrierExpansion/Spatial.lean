import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.Physical

/-! Absolute summability and original-source signed spatial assembly.
Actual finite absolute integrals and convergence are produced, not fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEvent WP.V5.Local.SupportConjugation
open WP.V5.Local.CarrierIntegrability WP.V5.Local.CarrierPartition
open WP.V5.BoundedCodes WP.V5.ActualSignedFibre WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (SP:SupportingPieceClassics B hc)
  (R:ℝ) (hR:0≤R) (j:ℕ) (f:WindowTuple R j→ℝ) (hf:Measurable f)
  (C:ℝ) (hC:0≤C) (hfC:∀a,|f a|≤C)

include l hR hf C hC hfC in
theorem physical_carrier_absolute_sum_finite :
    (∑'Y:CarrierImage B hc SP,
      physicalCarrierFibre B hc h SP R j (fun a=>ENNReal.ofReal |extendWindowTest f a|) Y)≠⊤ := by
  have hbound:∀a,|extendWindowTest f a|≤C:=fun a=>by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hfC t) a
  have htotal:=(nonannular_absolute_integral_lt_top B hc h SP l R hR j (extendWindowTest f) C hbound).ne
  have he:=nonannular_carrier_integral_partition B hc h SP R j
    (fun a=>ENNReal.ofReal |extendWindowTest f a|)
    (measurable_extendWindowTest f hf).abs.ennreal_ofReal
  exact he ▸ htotal

include l beta hR hf C hC hfC in
/-- Original physical signed fibres are summable, and their sum is the
original unnormalized signed nonannular tuple integral on the SAME source.
Pointwise native equality and integrability were proved in Physical. -/
theorem original_signed_physical_carrier_assembly :
    Summable (fun Y:CarrierImage B hc SP=>physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y) ∧
    (∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j
      (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (extendWindowTest f) fr
        ∂frameMeasure (sourceGroup B.surface h))=
      ∑'Y:CarrierImage B hc SP,physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y := by
  let A:=fun Y:CarrierImage B hc SP=>physicalCarrierFibre B hc h SP R j
    (fun a=>ENNReal.ofReal |extendWindowTest f a|) Y
  let P:=fun Y:CarrierImage B hc SP=>physicalCarrierFibre B hc h SP R j
    (fun a=>ENNReal.ofReal (extendWindowTest f a)) Y
  let N:=fun Y:CarrierImage B hc SP=>physicalCarrierFibre B hc h SP R j
    (fun a=>ENNReal.ofReal (-extendWindowTest f a)) Y
  have hA:(∑'Y,A Y)≠⊤:=physical_carrier_absolute_sum_finite B hc h l SP R hR j f hf C hC hfC
  have hPA:∀Y,P Y≤A Y:=fun Y=>lintegral_mono (quotientTupleSum_mono _ R j _ _ _ _
    (fun a=>ENNReal.ofReal_le_ofReal (le_abs_self (extendWindowTest f a))))
  have hNA:∀Y,N Y≤A Y:=fun Y=>lintegral_mono (quotientTupleSum_mono _ R j _ _ _ _
    (fun a=>ENNReal.ofReal_le_ofReal (neg_le_abs (extendWindowTest f a))))
  have hP:(∑'Y,P Y)≠⊤:=ne_top_of_le_ne_top hA (ENNReal.tsum_le_tsum hPA)
  have hN:(∑'Y,N Y)≠⊤:=ne_top_of_le_ne_top hA (ENNReal.tsum_le_tsum hNA)
  have hsp:=ENNReal.summable_toReal hP
  have hsn:=ENNReal.summable_toReal hN
  have hEq:(fun Y:CarrierImage B hc SP=>physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f) Y)=
      (fun Y=>(P Y).toReal-(N Y).toReal):=by
    funext Y
    exact (physical_carrier_window_parts B hc h l beta SP R hR j f hf C hC hfC Y).2.2
  refine ⟨?_,?_⟩
  · rw [hEq]
    exact hsp.sub hsn
  · have hm:=measurable_extendWindowTest f hf
    have hAbs:(∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j
        (nonannularPrimitiveTupleSubset B hc h SP j)
        (nonannularPrimitiveTupleSubset_invariant B hc h SP j)
        (fun a=>ENNReal.ofReal |extendWindowTest f a|) fr ∂frameMeasure (sourceGroup B.surface h))≠⊤:=by
      rw [nonannular_carrier_integral_partition B hc h SP R j _ hm.abs.ennreal_ofReal]
      exact hA
    have hparts:=signed_integral_parts (sourceGroup B.surface h) R j
      (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (extendWindowTest f) hm
      (frameMeasure (sourceGroup B.surface h)) hAbs
    rw [hEq,hparts.2,
      nonannular_carrier_integral_partition B hc h SP R j _ hm.ennreal_ofReal,
      nonannular_carrier_integral_partition B hc h SP R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) hm.neg.ennreal_ofReal]
    change (∑'Y,P Y).toReal-(∑'Y,N Y).toReal=∑'Y,((P Y).toReal-(N Y).toReal)
    rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hP),
      ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hN),hsp.tsum_sub hsn]

end WP.V5.SignedRecords
