import Papers.WP.Proof.Local.NonannularPairPartition.Positive

/-! The actual positive NON observable has a pointwise primitive-window
budget before ALL source surfaces, orders and bounded tests. -/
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
open WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.CarrierIntegrability
open WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation WP.V5.OuterSigned
open WP.V5.BoundedCodes WP.V5.Stage1.CoherentLift

/-- Pointwise sign comes from the original signed frame observable. -/
theorem actual_nonnegative_sourceSigned_nonneg
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) (hpos : ∀a,0≤f a) :
    0 ≤ sourceSigned B hc h R j f:=by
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
  unfold sourceSigned
  apply integral_nonneg
  intro fr
  unfold signedQuotientTupleSum
  rw [hm,hz,ENNReal.toReal_zero,sub_zero]
  exact ENNReal.toReal_nonneg

/-- The primitive cap precedes every actual source, arity and test. Its
real bound uses the SAME physical area of that actual source. -/
theorem actual_nonnegative_sourceSigned_uniform_bound (R : ℝ) (hR : 0≤R) :
    ∃M : ℕ,∀(B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
      (_l : SL2Lift (sourceDeck B.surface)) (_SP : SupportingPieceClassics B hc)
      (j : ℕ) (_hj : 0<j) (f : (Fin j→PSL2)→ℝ),Measurable f→(∀a,0≤f a)→
      ∀K : ℝ,0≤K→(∀a,|f a|≤K)→
      |sourceSigned B hc h R j f|≤(M : ℝ)^j*K*(B.surface.area univ).toReal:=by
  obtain ⟨M,hM⟩:=sourceNN_uniform_bound.{u,v} R hR
  refine ⟨M,?_⟩
  intro B hc h l SP j hj f hf hpos K hK hb
  have hp:=hM B hc h l j (fun a=>ENNReal.ofReal (f a)) (ENNReal.ofReal K)
    (fun a=>ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb a)))
  have htop : (M : ℝ≥0∞)^j*ENNReal.ofReal K*B.surface.area univ≠⊤:=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) B.surface.finite_area
  have he:=(actual_positive_sourceSigned_eq_physical_carrier_sum B hc h l SP R hR j hj f hf hpos K hb).2
  have hNN:=actual_sourceNN_eq_physical_carrier_sum B hc h SP R j hj _ hf.ennreal_ofReal
  have heq : ENNReal.ofReal (sourceSigned B hc h R j f)=sourceNN B hc h R j (fun a=>ENNReal.ofReal (f a)):=
    he.trans hNN.symm
  rw [←heq] at hp
  have hposS:=actual_nonnegative_sourceSigned_nonneg B hc h R j f hpos
  have hr:=ENNReal.toReal_mono htop hp
  rw [ENNReal.toReal_ofReal hposS] at hr
  simpa only [abs_of_nonneg hposS,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_natCast,ENNReal.toReal_ofReal hK] using hr

end WP.V5.Stage1.NonannularPairPartition
