import Papers.WP.Proof.Local.TwoCarrierTypedSigned.Objects

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairTypedSigned
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.SignedRecords WP.V5.BoundedCodes
open WP.V5.Local.SupportConjugation WP.V5.Local.FixedTuple WP.V5.Local.CarrierPartition
open WP.V5.Stage1.PairSigned
open WP.V5.Stage1.CoherentLift WP.V5.RawFibre WP.V5.Local.TupleIntegral WP.Geometry.HyperbolicCusps

/-- Absolute summability and exact polarization for the literal actual
ordered physical pair at fixed geometric types, on the SAME source. -/
theorem actual_typed_signed_pair_parts
    (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
    (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)
    (SP:SupportingPieceClassics B hc)(k1 k2:ℕ)(tg ta:Fin 2→ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    Summable (fun YZ:CarrierImage B hc SP×CarrierImage B hc SP=>
      if WP.V5.Stage1.PairTypeEvent.BarePhysicalPairType B hc l beta k1 k2 tg ta SP SP YZ then
        physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f.val) YZ.1*
          physicalSignedCarrierFibre B hc h SP S k (extendWindowTest q.val) YZ.2 else 0) ∧
    physicalTypedSignedPairSum B hc h l beta SP k1 k2 tg ta R S j k (extendWindowTest f.val) (extendWindowTest q.val)=
      (physicalTypedNNPairMass B hc h l beta SP k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a))).toReal-
      (physicalTypedNNPairMass B hc h l beta SP k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a))).toReal-
      (physicalTypedNNPairMass B hc h l beta SP k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (extendWindowTest q.val a))).toReal+
      (physicalTypedNNPairMass B hc h l beta SP k1 k2 tg ta R S j k
        (fun a=>ENNReal.ofReal (-extendWindowTest f.val a))
        (fun a=>ENNReal.ofReal (-extendWindowTest q.val a))).toReal:=by
  let F:(Bool→(Fin j→PSL2)→ℝ≥0∞):=fun b a=>ENNReal.ofReal
    (if b then extendWindowTest f.val a else -extendWindowTest f.val a)
  let Q:(Bool→(Fin k→PSL2)→ℝ≥0∞):=fun b a=>ENNReal.ofReal
    (if b then extendWindowTest q.val a else -extendWindowTest q.val a)
  let W:Bool→Bool→CarrierImage B hc SP×CarrierImage B hc SP→ℝ≥0∞:=fun b c YZ=>
    if WP.V5.Stage1.PairTypeEvent.BarePhysicalPairType B hc l beta k1 k2 tg ta SP SP YZ then
      physicalCarrierFibre B hc h SP R j (F b) YZ.1*
        physicalCarrierFibre B hc h SP S k (Q c) YZ.2 else 0
  have hF(b:Bool):∀a,F b a≤ENNReal.ofReal |extendWindowTest f.val a|:=by
    intro a
    cases b
    · exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    · exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hQ(b:Bool):∀a,Q b a≤ENNReal.ofReal |extendWindowTest q.val a|:=by
    intro a
    cases b
    · exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    · exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hmass(b c:Bool):(∑'YZ,W b c YZ)≠⊤:=by
    apply ne_top_of_le_ne_top (physical_pair_absolute_mass_finite B hc h SP l R S hR hS j k f q)
    exact (typed_mass_le_disjoint_mass B hc h l beta SP k1 k2 tg ta R S j k (F b) (Q c)).trans
      (physical_pair_mass_mono B hc h SP R S j k _ _ _ _ (hF b) (hQ c))
  have hsum(b c:Bool):Summable (fun YZ=>(W b c YZ).toReal):=ENNReal.summable_toReal (hmass b c)
  obtain ⟨C,hC,hfC⟩:=f.property.2
  obtain ⟨D,hD,hqD⟩:=q.property.2
  have hfparts(Y:CarrierImage B hc SP):=
    (physical_carrier_window_parts B hc h l beta SP R hR j f.val f.property.1 C hC
      (fun a=>by simpa only [Real.norm_eq_abs] using hfC a) Y).2.2
  have hqparts(Y:CarrierImage B hc SP):=
    (physical_carrier_window_parts B hc h l beta SP S hS k q.val q.property.1 D hD
      (fun a=>by simpa only [Real.norm_eq_abs] using hqD a) Y).2.2
  have he(YZ:CarrierImage B hc SP×CarrierImage B hc SP):
      (if WP.V5.Stage1.PairTypeEvent.BarePhysicalPairType B hc l beta k1 k2 tg ta SP SP YZ then
        physicalSignedCarrierFibre B hc h SP R j (extendWindowTest f.val) YZ.1*
          physicalSignedCarrierFibre B hc h SP S k (extendWindowTest q.val) YZ.2 else 0)=
      (W true true YZ).toReal-(W true false YZ).toReal-
        (W false true YZ).toReal+(W false false YZ).toReal:=by
    by_cases hd:WP.V5.Stage1.PairTypeEvent.BarePhysicalPairType B hc l beta k1 k2 tg ta SP SP YZ
    · rw [ite_eq_left hd,hfparts,hqparts]
      simp only [W,F,Q,Bool.false_eq_true,ite_true,ite_false,hd,ENNReal.toReal_mul]
      ring
    · simp only [W,ite_eq_right hd,ENNReal.toReal_zero,sub_zero,add_zero]
  have hlin:=((hsum true true).sub (hsum true false)).sub (hsum false true)
  have hall:=hlin.add (hsum false false)
  refine ⟨?_,?_⟩
  · exact (summable_congr he).mpr hall
  · unfold physicalTypedSignedPairSum
    calc
      _=∑'YZ,((W true true YZ).toReal-(W true false YZ).toReal-
          (W false true YZ).toReal+(W false false YZ).toReal):=tsum_congr he
      _=(∑'YZ,(W true true YZ).toReal)-(∑'YZ,(W true false YZ).toReal)-
          (∑'YZ,(W false true YZ).toReal)+(∑'YZ,(W false false YZ).toReal):=by
        rw [hlin.tsum_add (hsum false false),
          ((hsum true true).sub (hsum true false)).tsum_sub (hsum false true),
          (hsum true true).tsum_sub (hsum true false)]
      _=_:=by
        rw [←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hmass true true)),
          ←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hmass true false)),
          ←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hmass false true)),
          ←ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (hmass false false))]
        rfl

end WP.V5.Stage1.PairTypedSigned
