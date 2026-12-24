import Papers.WP.Proof.Local.TwoCarrierSignedSpatial.NNMass
import Papers.WP.Proof.Local.NonannularPairPartition.Positive
import Papers.WP.Proof.Local.GlobalDisjointPairWP.SourceLabels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v w
namespace WP.V5.Stage1.PairSigned
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.SignedRecords WP.V5.BoundedCodes
open WP.V5.Local.SupportConjugation WP.V5.Stage1.CoherentLift WP.V5.Stage1.FinitePrimitive
open WP.V5.OuterSigned WP.V5.Stage1.NonannularPairPartition WP.V5.Stage1.GlobalPairWP

/-- The original disjoint pair mass is bounded by the product of the
TWO genuine source NN observables, for independent windows and orders. -/
theorem physical_pair_mass_le_source_product
    (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
    (SP:SupportingPieceClassics B hc)(R S:ℝ)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q):
    physicalNNPairMass B hc h SP R S j k f q≤ sourceNN B hc h R j f*sourceNN B hc h S k q:=by
  have he:=physical_pair_mass_le_product B hc h SP R S j k f q
  rw [←actual_sourceNN_eq_physical_carrier_sum B hc h SP R j hj f hf,
    ←actual_sourceNN_eq_physical_carrier_sum B hc h SP S k hk q hq] at he
  exact he

/-- Genuine fixed-source WP absolute pair integrability. The primitive
window caps and SAME source Gauss--Bonnet area supply the bound; no
second-moment or wanted-integrability hypothesis is supplied. -/
theorem original_pair_WP_NN_finite
    {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
    {SB:SourceBundle A hcA}(g n:ℕ)(hs:WP.Stable g n)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:(Fin j→PSL2)→ℝ≥0∞)(hf:Measurable f)(q:(Fin k→PSL2)→ℝ≥0∞)(hq:Measurable q)
    (C D:ℝ≥0∞)(hC:C≠⊤)(hD:D≠⊤)(hfC:∀a,f a≤C)(hqD:∀a,q a≤D):
    (∫⁻X,originalDisjointPairSum (SB:=SB) A hcA hs R S j k f q X ∂wpProbability G g n)≠⊤:=by
  obtain ⟨M,hM⟩:=sourceNN_uniform_bound.{u,w} R hR
  obtain ⟨N,hN⟩:=sourceNN_uniform_bound.{u,w} S hS
  let V:=ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))
  let K:=((M:ℝ≥0∞)^j*C*V)*((N:ℝ≥0∞)^k*D*V)
  have hK:K≠⊤:=ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hD) ENNReal.ofReal_ne_top)
  have hp(X:G.Moduli g n (fun _=>0)):
      originalDisjointPairSum (SB:=SB) A hcA hs R S j k f q X≤K:=by
    let B:=A.model g n X
    let l:=chosenSourceLift B.surface
    let h:=SB.regularity g n hs X
    let SP:=originalSupportingPieces B (hcA g n X) l
    have hA:B.surface.area univ=V:=
      (SB.area_eq_source g n hs X).symm.trans (SB.actualArea g n hs X)
    have he:originalDisjointPairSum (SB:=SB) A hcA hs R S j k f q X=
        physicalNNPairMass B (hcA g n X) h SP R S j k f q:=
      (physical_pair_mass_eq_double B (hcA g n X) h SP R S j k f q).symm
    rw [he]
    have hprod:=mul_le_mul' (hM B (hcA g n X) h l j f C hfC)
      (hN B (hcA g n X) h l k q D hqD)
    rw [hA] at hprod
    exact (physical_pair_mass_le_source_product B (hcA g n X) h SP R S j k hj hk f hf q hq).trans hprod
  have hProb:wpProbability G g n univ≤1:=by
    rw [wpProbability,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_le_one _
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hK (ne_top_of_le_ne_top (by simp) hProb))
  exact (lintegral_mono hp).trans_eq (lintegral_const K)

end WP.V5.Stage1.PairSigned
