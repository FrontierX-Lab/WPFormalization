import Papers.WP.Proof.Local.NonannularPairPartition.Split
import Papers.WP.Proof.Local.OuterSignedCarrierWP.Signed

/-! The literal signed source statistic for a nonnegative bounded test is
the SAME actual physical-carrier NN sum, with genuine finiteness. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.NonannularPairPartition
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.CarrierPartition
open WP.V5.Local.CarrierIntegrability WP.V5.Local.FixedTuple WP.V5.OuterSigned
open WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift

/-- Exact original nonannular NN observable to its genuine carrier-image
partition; no measurable carrier choice, arity-zero claim or WP input. -/
theorem actual_sourceNN_eq_physical_carrier_sum
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (SP : SupportingPieceClassics B hc) (R : ℝ) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    sourceNN B hc h R j f=
      ∑'Y : CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y:=by
  have hset:=nonannularEvent_eq_physical B hc h SP j hj
  have hQ : quotientTupleSum (sourceGroup B.surface h) R j (nonannularEvent B hc h j)
      (nonannularEvent_invariant B hc h j) f=
    quotientTupleSum (sourceGroup B.surface h) R j (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) f:=by
    funext fr
    induction fr using Quotient.inductionOn with
    | h x=>
      change tupleSum _ _ _ (nonannularEvent B hc h j) f x=
        tupleSum _ _ _ (nonannularPrimitiveTupleSubset B hc h SP j) f x
      rw [hset]
  unfold sourceNN
  rw [hQ]
  exact nonannular_carrier_integral_partition B hc h SP R j f hf

/-- Genuine positive source identity, including its finite NN mass. The
signed source statistic is not replaced by an abstract positive model. -/
theorem actual_positive_sourceSigned_eq_physical_carrier_sum
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (SP : SupportingPieceClassics B hc)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) (hpos : ∀a,0≤f a)
    (C : ℝ) (hb : ∀a,|f a|≤C) :
    (∑'Y : CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j
      (fun a=>ENNReal.ofReal (f a)) Y)≠⊤ ∧
    ENNReal.ofReal (sourceSigned B hc h R j f)=
      ∑'Y : CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j
        (fun a=>ENNReal.ofReal (f a)) Y:=by
  have hfinite : sourceNN B hc h R j (fun a=>ENNReal.ofReal (f a))≠⊤:=
    sourceNN_finite B hc h l R hR j _ (ENNReal.ofReal C) ENNReal.ofReal_ne_top
      (fun a=>ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb a)))
  have hm : (fun a=>ENNReal.ofReal (-f a))=(fun _=>0):=by
    funext a
    exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (hpos a))
  have hz (fr : FrameBundle (sourceGroup B.surface h)) :
      quotientTupleSum (sourceGroup B.surface h) R j (nonannularEvent B hc h j)
        (nonannularEvent_invariant B hc h j) (fun _=>0) fr=0:=by
    induction fr using Quotient.inductionOn with
    | h x=>
      change tupleSum _ _ _ _ (fun _=>0) x=0
      simp [tupleSum,Set.indicator_apply]
  have hminus : sourceNN B hc h R j (fun a=>ENNReal.ofReal (-f a))=0:=by
    simp only [sourceNN,hm,hz,lintegral_zero]
  have hparts:=(sourceSigned_parts B hc h l R hR j f hf C hb).2
  rw [hminus,ENNReal.toReal_zero,sub_zero] at hparts
  have hphys:=actual_sourceNN_eq_physical_carrier_sum B hc h SP R j hj _ hf.ennreal_ofReal
  refine ⟨hphys ▸ hfinite,?_⟩
  rw [hparts,ENNReal.ofReal_toReal hfinite,hphys]

/-- The actual positive signed NONANNULAR source second moment splits
into the actual disjoint carrier sum and the literal overlap event. -/
theorem actual_positive_nonannular_square_partition
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (l : SL2Lift (sourceDeck B.surface)) (SP : SupportingPieceClassics B hc)
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j)
    (f : (Fin j→PSL2)→ℝ) (hf : Measurable f) (hpos : ∀a,0≤f a)
    (C : ℝ) (hb : ∀a,|f a|≤C) :
    (ENNReal.ofReal (sourceSigned B hc h R j f))^2=
    (∑'Y : CarrierImage B hc SP,∑'Z : CarrierImage B hc SP,
      if Disjoint Y.val Z.val then
        physicalCarrierFibre B hc h SP R j (fun a=>ENNReal.ofReal (f a)) Y*
          physicalCarrierFibre B hc h SP R j (fun a=>ENNReal.ofReal (f a)) Z else 0)+
    WP.V5.Stage1.OverlapSpatial.sourceOverlapIntegral B hc h SP R j
      (fun a b=>ENNReal.ofReal (f a)*ENNReal.ofReal (f b)):=by
  rw [(actual_positive_sourceSigned_eq_physical_carrier_sum B hc h l SP R hR j hj f hf hpos C hb).2,pow_two]
  exact physical_carrier_product_eq_disjoint_add_overlap B hc h SP R j _ _ hf.ennreal_ofReal hf.ennreal_ofReal

end WP.V5.Stage1.NonannularPairPartition
