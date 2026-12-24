import Papers.WP.Proof.Local.SourceSignedCutIntegral.Complete
import Papers.WP.Proof.Local.SourceRootTypes.Cases
import Papers.WP.Proof.Local.CuspLargeRootExpansion.Values

/-! The original signed tuple cut expectation prior to any exterior-count
argument. The classification by geometric root type also works when only
the cusp count is large, which includes the genus-zero source of W.7. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.SignedCutIntegral
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.RawFibre
open WP.V5.GenuineChildCut WP.V5.CutSupport WP.V5.NativeRootBudget WP.V5.CutRootWP
open WP.V5.Stage1.TrueCutRecording WP.V5.OuterSigned WP.V5.RootType

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

section Child

variable {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
  (M : ℕ) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)

include hF in
private theorem positive_child_lintegral_eq_ofReal (f : BorelWindowTest R j) (x : PositiveLengths r) :
    (∫⁻ Y : PieceTuple (G := G) D x.val, carrierObservable W0 S D st M R j
      (fun a => ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) =
    ENNReal.ofReal (∫ Y : PieceTuple (G := G) D x.val,
      signedRootValue F D st M R hR j hj (positiveTest f) x Y ∂pieceWP (G := G) D x.val) := by
  have hNon (Y : PieceTuple (G := G) D x.val) : 0 ≤ signedRootValue F D st M R hR j hj (positiveTest f) x Y := by
    unfold signedRootValue
    apply Finset.sum_nonneg
    intro c _
    by_cases h : legitimateRoot D M c
    · rw [ite_eq_left h]
      exact actual_family_positive_nonneg W0 S F hF _ _ (st c) _ _ R hR j hj f _
    · rw [ite_eq_right h]
  have hEq (Y : PieceTuple (G := G) D x.val) :
      carrierObservable W0 S D st M R j (fun a => ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal ⟨x,Y⟩ =
        ENNReal.ofReal (signedRootValue F D st M R hR j hj (positiveTest f) x Y) := by
    unfold carrierObservable signedRootValue
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => by
      by_cases h : legitimateRoot D M c
      · rw [ite_eq_left h]
        exact actual_family_positive_nonneg W0 S F hF _ _ (st c) _ _ R hR j hj f _
      · rw [ite_eq_right h])]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : legitimateRoot D M c
    · simp only [ite_eq_left h]
      exact (positive_component_eq W0 S F hF D st R hR j hj f c ⟨x,Y⟩).symm
    · simp only [ite_eq_right h,ENNReal.ofReal_zero]
  rw [lintegral_congr hEq]
  exact (ofReal_integral_eq_lintegral_ofReal
    (integrable_signedRootValue W0 S F hF D st M R hR j hj (positiveTest f) x)
    (Filter.Eventually.of_forall hNon)).symm

include hF in
private theorem signed_child_wp_parts_all_types (f : BorelWindowTest R j) (x : PositiveLengths r) :
    signedRootWPValue F D st M R hR j hj f x =
      (∫⁻ Y : PieceTuple (G := G) D x.val, carrierObservable W0 S D st M R j
        (fun a => ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal ⟨x,Y⟩ ∂pieceWP (G := G) D x.val).toReal-
      (∫⁻ Y : PieceTuple (G := G) D x.val, carrierObservable W0 S D st M R j
        (fun a => ENNReal.ofReal (-extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal ⟨x,Y⟩ ∂pieceWP (G := G) D x.val).toReal := by
  have hp := positive_child_lintegral_eq_ofReal W0 S F hF D st M R hR j hj f x
  have hn := positive_child_lintegral_eq_ofReal W0 S F hF D st M R hR j hj (negateTest f) x
  simp only [extend_negateTest] at hn
  have hnon (q : BorelWindowTest R j) (Y : PieceTuple (G := G) D x.val) :
      0 ≤ signedRootValue F D st M R hR j hj (positiveTest q) x Y := by
    unfold signedRootValue
    apply Finset.sum_nonneg
    intro c _
    by_cases h : legitimateRoot D M c
    · rw [ite_eq_left h]
      exact actual_family_positive_nonneg W0 S F hF _ _ (st c) _ _ R hR j hj q _
    · rw [ite_eq_right h]
  have hSplit (Y : PieceTuple (G := G) D x.val) : signedRootValue F D st M R hR j hj f x Y =
      signedRootValue F D st M R hR j hj (positiveTest f) x Y-
        signedRootValue F D st M R hR j hj (negativeTest f) x Y := by
    unfold signedRootValue
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : legitimateRoot D M c
    · simp only [ite_eq_left h]
      exact actual_family_parts W0 S F hF _ _ (st c) _ _ R hR j hj f _
    · simp only [ite_eq_right h,sub_self]
  rw [hp,hn, ENNReal.toReal_ofReal (integral_nonneg (hnon f)),
    ENNReal.toReal_ofReal (integral_nonneg (hnon (negateTest f))),
    ← signed_child_product_factorization W0 S F hF D st M R hR j hj f x,
    integral_congr_ae (Filter.Eventually.of_forall hSplit),
    integral_sub (integrable_signedRootValue W0 S F hF D st M R hR j hj (positiveTest f) x)
      (integrable_signedRootValue W0 S F hF D st M R hR j hj (negativeTest f) x)]
  rfl

end Child

section Source

variable (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (R : ℝ) (j : ℕ)

private def physicalCaseNN (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : CutCase T g n R j) (x : PositiveLengths q.1.val) : ℝ≥0∞ :=
  caseCoefficient T g n R j q *
    ((∫⁻ Y : PieceTuple (G := G) (T.cut q.2) x.val,
      carrierObservable W0 S (T.cut q.2) (T.cut_stable q.2) (rootCap R j) R j f hf ⟨x,Y⟩
        ∂pieceWP (G := G) (T.cut q.2) x.val)*∏ e, ENNReal.ofReal (x.val e))

private theorem physical_cases_eq_cut_integral (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∑ q : CutCase T g n R j, ∫⁻ x, physicalCaseNN W0 S T g n R j f hf q x
      ∂caseMeasure T g n R j q) = cutIntegral A hc T W0 S (g := g) (n := n) R j f hf := by
  rw [Fintype.sum_sigma]
  unfold cutIntegral
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  rw [cutRootIntegral,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  unfold physicalCaseNN
  rw [lintegral_const_mul' _ _ (caseCoefficient_ne_top T g n R j ⟨r,o⟩)]
  dsimp only [caseCoefficient,caseMeasure]
  exact mul_assoc _ _ _

variable (hs : WP.Stable g n) (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (hR : 0 ≤ R)

include hs h11 h20 hR in
private theorem measurable_physical_case (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : CutCase T g n R j) : Measurable (physicalCaseNN W0 S T g n R j f hf q) := by
  let beta := sourceCuspEquiv W0 g n hs
  have hLabels : SourceLabelsAgree A hc beta W0 hs := fun X i => sourceCuspEquiv_labels W0 g n hs X i
  obtain ⟨_,_,hLaw⟩ := actual_ordered_root_wp_integration (SB := SB) A T hc W0 S beta hs
    (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) hLabels h11 h20 (r := q.1.val)
  have hm := (hLaw R hR j f hf).2.1 q.2
  have hJac : Measurable (fun x : PositiveLengths q.1.val => ∏ e, ENNReal.ofReal (x.val e)) := by
    apply Finset.measurable_prod
    intro e _
    exact ((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal
  exact measurable_const.mul (hm.mul hJac)

include hF in
private theorem caseSigned_eq_physical_parts (hj : 0 < j) (f : BorelWindowTest R j)
    (q : CutCase T g n R j) (x : PositiveLengths q.1.val) :
    caseSigned F T g n R hR j hj f q x =
      (physicalCaseNN W0 S T g n R j (fun a => ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal q x).toReal-
      (physicalCaseNN W0 S T g n R j (fun a => ENNReal.ofReal (-extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal q x).toReal := by
  have hJ : (∏ e, ENNReal.ofReal (x.val e)).toReal = ∏ e, x.val e := by
    rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl (fun e _ => ENNReal.toReal_ofReal (x.property e).le)
  unfold caseSigned physicalCaseNN
  rw [signed_child_wp_parts_all_types W0 S F hF (T.cut q.2) (T.cut_stable q.2) (rootCap R j) R hR j hj f x]
  simp only [ENNReal.toReal_mul,hJ]
  ring

include hF h11 h20 in
/-- Exact signed original root WP integration, for all stable signatures
where the registered classical cut law applies. No exterior component or
large genus is needed for this original cut-indexed expression. -/
theorem original_signed_cut_cases_all_types (hj : 0 < j) (f : BorelWindowTest R j) :
    (∀ q : CutCase T g n R j, Integrable (caseSigned F T g n R hR j hj f q) (caseMeasure T g n R j q)) ∧
    (∫ X, sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f.val)
      ∂G.wpMeasure g n (fun _ => 0)) =
      ∑ q : CutCase T g n R j, ∫ x, caseSigned F T g n R hR j hj f q x ∂caseMeasure T g n R j q := by
  let beta := sourceCuspEquiv W0 g n hs
  have hLabels : SourceLabelsAgree A hc beta W0 hs := fun X i => sourceCuspEquiv_labels W0 g n hs X i
  obtain ⟨C,hC,hBound⟩ := f.property.2
  have hSource := sourceSigned_wp_eq_cut_parts (SB := SB) A hc hs T W0 S beta hLabels h11 h20 R hR j hj
    f.val f.property.1 C hC hBound
  dsimp only at hSource
  let fp := fun a => ENNReal.ofReal (extendWindowTest f.val a)
  let fn := fun a => ENNReal.ofReal (-extendWindowTest f.val a)
  have hfp : Measurable fp := (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
  have hfn : Measurable fn := (measurable_extendWindowTest f.val f.property.1).neg.ennreal_ofReal
  let cp := physicalCaseNN W0 S T g n R j fp hfp
  let cn := physicalCaseNN W0 S T g n R j fn hfn
  have hp (q : CutCase T g n R j) : Measurable (cp q) :=
    measurable_physical_case W0 S T g n R j hs h11 h20 hR fp hfp q
  have hn (q : CutCase T g n R j) : Measurable (cn q) :=
    measurable_physical_case W0 S T g n R j hs h11 h20 hR fn hfn q
  have hep := physical_cases_eq_cut_integral W0 S T g n R j fp hfp
  have hen := physical_cases_eq_cut_integral W0 S T g n R j fn hfn
  have hfpFin : (∑ q : CutCase T g n R j, ∫⁻ x, cp q x ∂caseMeasure T g n R j q) ≠ ⊤ := by
    change (∑ q : CutCase T g n R j, ∫⁻ x, physicalCaseNN W0 S T g n R j fp hfp q x ∂caseMeasure T g n R j q) ≠ ⊤
    rw [hep]
    exact hSource.1
  have hfnFin : (∑ q : CutCase T g n R j, ∫⁻ x, cn q x ∂caseMeasure T g n R j q) ≠ ⊤ := by
    change (∑ q : CutCase T g n R j, ∫⁻ x, physicalCaseNN W0 S T g n R j fn hfn q x ∂caseMeasure T g n R j q) ≠ ⊤
    rw [hen]
    exact hSource.2.1
  have hSum := finite_NN_signed_parts (caseMeasure T g n R j) cp cn hp hn hfpFin hfnFin
  have hEq (q : CutCase T g n R j) (x : PositiveLengths q.1.val) :
      caseSigned F T g n R hR j hj f q x = (cp q x).toReal-(cn q x).toReal :=
    caseSigned_eq_physical_parts W0 S F hF T g n R j hR hj f q x
  refine ⟨fun q => (hSum.1 q).congr (Filter.Eventually.of_forall (fun x => (hEq q x).symm)),?_⟩
  calc
    _ = (cutIntegral A hc T W0 S (g := g) (n := n) R j fp hfp).toReal-
        (cutIntegral A hc T W0 S (g := g) (n := n) R j fn hfn).toReal := hSource.2.2
    _ = (∑ q : CutCase T g n R j, ∫⁻ x, cp q x ∂caseMeasure T g n R j q).toReal-
        (∑ q : CutCase T g n R j, ∫⁻ x, cn q x ∂caseMeasure T g n R j q).toReal := by
      rw [← hep,← hen]
    _ = ∑ q : CutCase T g n R j, ∫ x, (cp q x).toReal-(cn q x).toReal ∂caseMeasure T g n R j q := hSum.2
    _ = _ := Finset.sum_congr rfl (fun q _ => integral_congr_ae (Filter.Eventually.of_forall (fun x => (hEq q x).symm)))

include hF h11 h20 in
/-- Cusp-large form of the original signed rooted WP expansion. The
specialization to genus zero preserves the actual signed frame integrals,
complete ordered root types, physical cut measures and WP normalization. -/
theorem original_signed_wp_type_cases_large_cusps (hLarge : rootCap R j+2 < n)
    (hj : 0 < j) (f : BorelWindowTest R j) :
    (∀ q : CutCase T g n R j, Integrable (typeExpandedCase F T g n R hR j hj f q) (caseMeasure T g n R j q)) ∧
    (∫ X, sourceSigned (A.model g n X) (hc g n X) (SB.regularity g n hs X) R j (extendWindowTest f.val)
      ∂wpProbability G g n) =
      (∑ q : CutCase T g n R j, ∫ x, typeExpandedCase F T g n R hR j hj f q x ∂caseMeasure T g n R j q)/
        cuspVolume G g n := by
  obtain ⟨hi,hMean⟩ := original_signed_cut_cases_all_types W0 S F hF T g n R j hs h11 h20 hR hj f
  have he (q : CutCase T g n R j) (x : PositiveLengths q.1.val) :
      typeExpandedCase F T g n R hR j hj f q x = caseSigned F T g n R hR j hj f q x := by
    unfold typeExpandedCase
    rw [WP.V5.CuspRootExpansion.rootTypeExpandedValue_eq_cusp (T.cut q.2) g (T.cut_connected q.2)
      (T.cut_euler q.2) (T.cut_stable q.2) (rootCap R j) hLarge]
    rfl
  refine ⟨fun q => (hi q).congr (Filter.Eventually.of_forall (fun x => (he q x).symm)),?_⟩
  simp_rw [he]
  rw [wpProbability,integral_smul_measure,hMean,ENNReal.toReal_inv,smul_eq_mul]
  simp only [cuspVolume,wpVolume,div_eq_mul_inv,mul_comm]

end Source
end WP.V5.SignedCutIntegral
