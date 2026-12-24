import Papers.WP.Proof.Local.ActualSignedCarrierExpansion.RootSigned

/-! Signed spatial expansion over ALL original actual rooted cuts. Every
NN-to-real step uses proved finiteness; no Bochner default or missing
summability hypothesis is used. WP/slot/orbifold assembly remains separate. -/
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
open WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation WP.V5.Local.CarrierPartition
open WP.V5.Local.CarrierIntegrability
open WP.V5.BoundedCodes WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.RootedWindows WP.V5.NativeRootBudget WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

/-- An actual finite rooted-cut NN sum, with every NN finiteness condition
supplied below by the bounded Window producer. -/
theorem finite_weighted_roots_toReal (K:ℕ) (W R:ℝ) (j:ℕ) (g:(Fin j→PSL2)→ℝ≥0∞)
    (hfinite:∀s:ℕ,∀a:OrderedRoot B hc l beta s W,orderedRootNN B hc h l beta R j g a≠⊤) :
    (∑s∈Finset.range K,(s.factorial:ℝ≥0∞)⁻¹*
      ∑'a:OrderedRoot B hc l beta s W,orderedRootNN B hc h l beta R j g a).toReal=
    ∑s∈Finset.range K,(s.factorial:ℝ)⁻¹*
      ∑'a:OrderedRoot B hc l beta s W,(orderedRootNN B hc h l beta R j g a).toReal := by
  have hi(s:ℕ):(∑'a:OrderedRoot B hc l beta s W,orderedRootNN B hc h l beta R j g a)≠⊤:=by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr (fun a _=>hfinite s a)
  rw [ENNReal.toReal_sum (fun s _=>ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero s)) (hi s))]
  apply Finset.sum_congr rfl
  intro s _hs
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.tsum_toReal_eq (hfinite s)]

variable (SP:SupportingPieceClassics B hc) (R:ℝ) (hR:0≤R) (j:ℕ)
  (f:WindowTuple R j→ℝ) (hf:Measurable f) (C:ℝ) (hC:0≤C) (hfC:∀a,|f a|≤C)

include l beta hR hf C hC hfC in
/-- The original signed nonannular tuple frame integral equals a genuine
finite sum over ALL actual ordered cut Windows and ALL their actual star
roots, with edge 1/r! and the SAME full-support signed native integrals.
No physical box/topology/integrability/result field is added. -/
theorem original_signed_source_finite_actual_cut_expansion :
    (∫fr,signedQuotientTupleSum (sourceGroup B.surface h) R j
      (nonannularPrimitiveTupleSubset B hc h SP j)
      (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (extendWindowTest f) fr
        ∂frameMeasure (sourceGroup B.surface h))=
    ∑s∈Finset.range (rootCap R j+3),(s.factorial:ℝ)⁻¹*
      ∑'a:OrderedRoot B hc l beta s (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)),
        signedFibre (orderedRootGroup B hc h l beta a) R j (extendWindowTest f) := by
  let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  let K:=rootCap R j+3
  let fp:=fun a=>ENNReal.ofReal (extendWindowTest f a)
  let fn:=fun a=>ENNReal.ofReal (-extendWindowTest f a)
  have hm:=measurable_extendWindowTest f hf
  have hp:Measurable fp:=hm.ennreal_ofReal
  have hn:Measurable fn:=hm.neg.ennreal_ofReal
  have hparts (s:ℕ) (a:OrderedRoot B hc l beta s W):=
    actual_ordered_window_parts B hc h l beta a R hR j f hf C hC hfC
  have hpf:∀s:ℕ,∀a:OrderedRoot B hc l beta s W,orderedRootNN B hc h l beta R j fp a≠⊤:=
    fun s a=>(hparts s a).2.1
  have hnf:∀s:ℕ,∀a:OrderedRoot B hc l beta s W,orderedRootNN B hc h l beta R j fn a≠⊤:=
    fun s a=>(hparts s a).2.2.1
  have hbound:∀a,|extendWindowTest f a|≤C:=fun a=>by
    simpa only [Real.norm_eq_abs] using extendWindowTest_bound f C hC
      (fun t=>by simpa only [Real.norm_eq_abs] using hfC t) a
  have hAbs:=(nonannular_absolute_integral_lt_top B hc h SP l R hR j (extendWindowTest f) C hbound).ne
  have hglobal:=signed_integral_parts (sourceGroup B.surface h) R j
    (nonannularPrimitiveTupleSubset B hc h SP j)
    (nonannularPrimitiveTupleSubset_invariant B hc h SP j) (extendWindowTest f) hm
    (frameMeasure (sourceGroup B.surface h)) hAbs
  have hplus:=nonannular_carrier_integral_partition B hc h SP R j fp hp
  have hminus:=nonannular_carrier_integral_partition B hc h SP R j fn hn
  have hplusCut:=original_carriers_eq_finite_ordered_roots B hc h l beta R j fp SP hR hp
  have hminusCut:=original_carriers_eq_finite_ordered_roots B hc h l beta R j fn SP hR hn
  have hpEq:=hplus.trans hplusCut
  have hnEq:=hminus.trans hminusCut
  rw [hglobal.2,hpEq,hnEq,
    finite_weighted_roots_toReal B hc h l beta K W R j fp hpf,
    finite_weighted_roots_toReal B hc h l beta K W R j fn hnf,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _hs
  rw [←mul_sub]
  apply congrArg ((s.factorial:ℝ)⁻¹*·)
  rw [tsum_fintype,tsum_fintype,tsum_fintype,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  exact (hparts s a).2.2.2.2.symm

end WP.V5.SignedRecords
