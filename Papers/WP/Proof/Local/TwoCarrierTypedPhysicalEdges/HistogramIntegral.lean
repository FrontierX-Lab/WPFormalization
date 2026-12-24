import Papers.WP.Proof.Local.TwoCarrierTypedPhysicalEdges.Measurable

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedEdges
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceUnbox WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.PairHistogram WP.Critical WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.FullJointMatching WP.V5.Stage1.FullPairAdmissible WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hcA:CompleteAmbient A}
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
     signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
       R j (extendWindowTest f.val))

private theorem finite_integral_identity {X C A0:Type*}[MeasurableSpace X][Fintype C]
    (mu:Measure X)(s:Finset A0)(c:A0→ℝ≥0∞)(K:C→X→ℝ≥0∞)(V:A0→X→ℝ≥0∞)
    (hmK:∀i,Measurable (K i))(hmV:∀a∈s,Measurable (V a))
    (he:∀x,(∑i,K i x)=∑a∈s,c a*V a x):
    (∑i,∫⁻x,K i x ∂mu)=∑a∈s,c a*(∫⁻x,V a x ∂mu):=by
  calc
    _=∫⁻x,∑i,K i x ∂mu:=(lintegral_finsetSum _ (fun i _=>hmK i)).symm
    _=∫⁻x,∑a∈s,c a*V a x ∂mu:=lintegral_congr_ae (Filter.Eventually.of_forall he)
    _=_:=by
      rw [lintegral_finsetSum _ (fun a ha=>(hmV a ha).const_mul (c a))]
      apply Finset.sum_congr rfl
      intro a ha
      exact lintegral_const_mul _ (hmV a ha)

include hF in
/-- Exact original cusp-label multinomial inside the canonical physical
length integral, with measurability derived from the SAME actual source. -/
theorem canonical_exterior_eq_printed (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    canonicalExteriorIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q=
      printedExteriorIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  unfold canonicalExteriorIntegral printedExteriorIntegral
  apply tsum_congr
  intro p
  rw [ENNReal.tsum_prod']
  apply tsum_congr
  intro h
  rw [tsum_fintype]
  let J:PositiveLengths (Fintype.card p.Edge)→ℝ≥0∞:=fun y=>∏i,ENNReal.ofReal (y.val i)
  have hJ:Measurable J:=Finset.measurable_prod _
    (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  apply finite_integral_identity
    (positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W))
    (Finset.finsuppAntidiag Finset.univ n)
    (fun a=>(n.factorial:ℝ≥0∞)/
      (((a (selectedRoots p 0)).factorial:ℝ≥0∞)*((a (selectedRoots p 1)).factorial:ℝ≥0∞)*
        ∏v∈(Finset.univ.erase (selectedRoots p 0)).erase (selectedRoots p 1),((a v).factorial:ℝ≥0∞)))
    (fun cs y=>(if ExteriorTypes p h (cutCuspHistogram cs) tg ta then
      WP.V5.Stage1.JointPositiveKernel.admissiblePositiveKernel F g M p (h,cs) (Equiv.refl _) y R S hR hS j k hj hk f q else 0)*J y)
    (fun a y=>(if ExteriorTypes p h a tg ta then
      histogramAdmissiblePositiveKernel F g M p (Equiv.refl _) h a y R S hR hS j k hj hk f q else 0)*J y)
  · intro cs
    by_cases ht:ExteriorTypes p h (cutCuspHistogram cs) tg ta
    · simp only [ht,ite_true]
      exact (WP.V5.Stage1.PairKernelUpper.measurable_admissible_positive_kernel W0 S0 F hF g M p (h,cs)
        (Equiv.refl _) R S hR hS j k hj hk f q).mul hJ
    · simp only [ht,ite_false,zero_mul]
      exact measurable_const
  · intro a ha
    exact (measurable_typed_exterior_histogram W0 S0 F hF g M p (Equiv.refl _) h a
      ((Finset.mem_finsuppAntidiag'.mp ha).1) tg ta R S hR hS j k hj hk f q).mul hJ
  · intro y
    have he:=congrArg (fun z:ℝ≥0∞=>z*J y)
      (typed_exterior_cusp_multinomial (n:=n) F g M p (Equiv.refl _) h tg ta y R S hR hS j k hj hk f q)
    simpa only [Finset.sum_mul,mul_assoc,exterior_matches,empty_matches] using he

include hF in
/-- The b=0 branch has the same exact integral multinomial, with only
its TWO true cusp/genus coordinates and no fabricated exterior factor. -/
theorem canonical_empty_eq_printed (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    canonicalEmptyIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q=
      printedEmptyIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  unfold canonicalEmptyIntegral printedEmptyIntegral
  apply tsum_congr
  intro p
  apply tsum_congr
  intro h0
  apply tsum_congr
  intro h1
  rw [tsum_fintype]
  let J:PositiveLengths (Fintype.card (EmptyPair p.val))→ℝ≥0∞:=fun y=>∏i,ENNReal.ofReal (y.val i)
  have hJ:Measurable J:=Finset.measurable_prod _
    (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  apply finite_integral_identity
    (positiveLengthMeasure.restrict (physicalBox (Fintype.card (EmptyPair p.val)) W))
    (Finset.finsuppAntidiag Finset.univ n)
    (fun a=>(n.factorial:ℝ≥0∞)/(((a 0).factorial:ℝ≥0∞)*((a 1).factorial:ℝ≥0∞)))
    (fun cs y=>(if EmptyTypes h0 h1 (cutCuspHistogram cs) tg ta then
      emptyAdmissiblePositiveKernel F p.val p.property h0 h1 cs (Equiv.refl _) g M y R S hR hS j k hj hk f q else 0)*J y)
    (fun a y=>(if EmptyTypes h0 h1 a tg ta then
      emptyHistogramAdmissibleKernel F p.val p.property h0 h1 a (Equiv.refl _) g M y R S hR hS j k hj hk f q else 0)*J y)
  · intro cs
    by_cases ht:EmptyTypes h0 h1 (cutCuspHistogram cs) tg ta
    · simp only [ht,ite_true]
      exact (WP.V5.Stage1.FullPairPhysical.measurable_empty_admissible_kernel W0 S0 F hF
        p.val p.property h0 h1 cs (Equiv.refl _) g M R S hR hS j k hj hk f q).mul hJ
    · simp only [ht,ite_false,zero_mul]
      exact measurable_const
  · intro a ha
    exact (measurable_typed_empty_histogram W0 S0 F hF p.val p.property h0 h1 a
      ((Finset.mem_finsuppAntidiag'.mp ha).1) (Equiv.refl _) tg ta g M R S hR hS j k hj hk f q).mul hJ
  · intro y
    have he:=congrArg (fun z:ℝ≥0∞=>z*J y)
      (typed_empty_cusp_multinomial (n:=n) F p.val p.property h0 h1 (Equiv.refl _) tg ta g M y
        R S hR hS j k hj hk f q)
    simpa only [Finset.sum_mul,mul_assoc,exterior_matches,empty_matches] using he

include hF in
/-- The full all-branch canonical integral has exactly the printed cusp
multinomial and both ordered slot factorials, with unchanged root caps. -/
theorem canonical_allocation_eq_printed (g n M k1 k2:ℕ)(tg ta:Fin 2→ℕ)(W R S:ℝ)(hR:0≤R)(hS:0≤S)
    (j k:ℕ)(hj:0<j)(hk:0<k)(f:BorelWindowTest R j)(q:BorelWindowTest S k):
    canonicalAllocationIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q=
      printedAllocationIntegral F g n M k1 k2 tg ta W R S hR hS j k hj hk f q:=by
  unfold canonicalAllocationIntegral printedAllocationIntegral
  apply congrArg (fun z:ℝ≥0∞=>((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*z)
  exact congrArg₂ (fun a b:ℝ≥0∞=>a+b)
    (canonical_exterior_eq_printed W0 S0 F hF g n M k1 k2 tg ta W R S hR hS j k hj hk f q)
    (canonical_empty_eq_printed W0 S0 F hF g n M k1 k2 tg ta W R S hR hS j k hj hk f q)

end WP.V5.Stage1.PairTypedEdges
