import Papers.WP.Proof.Local.TwoRootSourceLeading.Actual

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSourceLeading
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

open WP.V5.Stage1.PairFunctional WP.V5.Spectral WP.V5.GenuineChildCut
open WP.V5.Stage1.PairSourceWeight WP.V5.CutEdgeReindex WP.V5.Stage1.PairKernelUpper
open WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.PairKernelFold
open WP.Task2.CoefficientsWindows
open WP.Critical WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.PairKernelUpper
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.LeadingCompact
/-- Each actual finite-density candidate is nonnegative on the common positive length measure. -/
theorem candidateGeometry_nonnegative {k1 k2 : ℕ}
    (x : LeadingIndex k1 k2) (d : Fin (Fintype.card (Vertex x.1.val)+1) → ℕ)
    (a0 a1 : ℕ) (hd0 : d (selectedRoots x.1.val 0) = a0)
    (hd1 : d (selectedRoots x.1.val 1) = a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0 < lam) (y : PositiveLengths (Fintype.card x.1.val.Edge)) :
    0 ≤ candidateGeometry P G x d lam y := by
  have hCoeff : 0 < (((k1.factorial : ℝ) * (k2.factorial : ℝ))⁻¹) := by positivity
  apply nonneg_of_mul_nonneg_right _ hCoeff
  rw [actual_candidate_geometric_rebase x d a0 a1 hd0 hd1 st0 st1 lam hlam y]
  have h0 : 0 ≤ wpVolume G 0 (a0+k1)
      (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val) /
        (2 * Real.pi^2)^WP.dimension 0 (a0+k1) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  have h1 : 0 ≤ wpVolume G 0 (a1+k2)
      (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val) /
        (2 * Real.pi^2)^WP.dimension 0 (a1+k2) :=
    div_nonneg ENNReal.toReal_nonneg (by positivity)
  exact mul_nonneg
    (mul_nonneg (mul_nonneg h0 h1) (attachmentCoefficient_nonneg lam hlam _ _ _))
    (attachmentCoefficient_nonneg lam hlam _ _ _)

include hF in
/-- The complete fixed planar model sum equals the product of the
two actual rooted WP attachment integrals. Each candidate contributes
once and the physical Jacobian is accounted for by its actual length rebase. -/
theorem actual_planar_model_integrals_eq_product {k1 k2 : ℕ}
    (d : (p : {p : SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})→
      Fin (Fintype.card (Vertex p.val)+1)→ℕ)
    (a0 a1 : ℕ)
    (hd0 : ∀p,d p (selectedRoots p.val 0)=a0)
    (hd1 : ∀p,d p (selectedRoots p.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (W R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
    (∑p : {p : SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
      ∫⁻y : PositiveLengths (Fintype.card p.val.Edge),
        ENNReal.ofReal (sourceWPIntegral F 0 a0 k1 st0 (firstSourceLengths p.val y).val
          (firstSourceLengths p.val y).property R hR j hj (positiveTest f)/
          wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p.val y).val))*
        ENNReal.ofReal (sourceWPIntegral F 0 a1 k2 st1 (secondSourceLengths p.val y).val
          (secondSourceLengths p.val y).property S hS k hk (positiveTest q)/
          wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p.val y).val))*
        ENNReal.ofReal (fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
          (fun _=>0) (d p) lam y.val)*∏e,ENNReal.ofReal (y.val e)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W))=
    (∑i : Fin k1,∫⁻L : PositiveLengths k1,
      ENNReal.ofReal (attachmentDensity P G lam a0 L i
        (sourceWPIntegral F 0 a0 k1 st0 L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑i : Fin k2,∫⁻L : PositiveLengths k2,
      ENNReal.ofReal (attachmentDensity P G lam a1 L i
        (sourceWPIntegral F 0 a1 k2 st1 L.val L.property S hS k hk (positiveTest q)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k2 W)):=by
  let C : ℝ≥0∞:=ENNReal.ofReal (((k1.factorial : ℝ)*(k2.factorial : ℝ))⁻¹)
  have hC : C=((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹:=by
    dsimp only [C]
    rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast]
  let J0:=fun L : PositiveLengths k1=>sourceWPIntegral F 0 a0 k1 st0 L.val L.property R hR j hj (positiveTest f)
  let J1:=fun L : PositiveLengths k2=>sourceWPIntegral F 0 a1 k2 st1 L.val L.property S hS k hk (positiveTest q)
  let V0:=fun L : PositiveLengths k1=>wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 L.val)
  let V1:=fun L : PositiveLengths k2=>wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 L.val)
  let I:=fun (p : {p : SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})
    (y : PositiveLengths (Fintype.card p.val.Edge))=>
      ENNReal.ofReal (J0 (firstSourceLengths p.val y)/V0 (firstSourceLengths p.val y))*
      ENNReal.ofReal (J1 (secondSourceLengths p.val y)/V1 (secondSourceLengths p.val y))*
      ENNReal.ofReal (fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
        (fun _=>0) (d p) lam y.val)*∏e,ENNReal.ofReal (y.val e)
  have hpattern (p : {p : SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected}) :
      C*(∫⁻y,I p y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W))=
      ∑v : {v //v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},
        actualCandidateIntegral P G ⟨p,v⟩ (d p) a0 a1 lam W J0 J1:=by
    let Gv:=fun (v : {v //v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)})
      (y : PositiveLengths (Fintype.card p.val.Edge))=>
        C*ENNReal.ofReal (J0 (firstSourceLengths p.val y)/V0 (firstSourceLengths p.val y))*
          ENNReal.ofReal (J1 (secondSourceLengths p.val y)/V1 (secondSourceLengths p.val y))*
          ENNReal.ofReal (candidateGeometry P G ⟨p,v⟩ (d p) lam y)*∏e,ENNReal.ofReal (y.val e)
    have hL:=measurable_pair_source_vectors p.val (Equiv.refl _)
    have h0 : Measurable (firstSourceLengths p.val):=hL.1
    have h1 : Measurable (secondSourceLengths p.val):=hL.2
    have hJ : Measurable (fun y : PositiveLengths (Fintype.card p.val.Edge)=>∏e,ENNReal.ofReal (y.val e)):=
      Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
    have hm (v) : Measurable (Gv v):=by
      let x : LeadingIndex k1 k2:=⟨p,v⟩
      have hh:=((measurable_actual_source_attachment W0 S0 F hF a0 k1 st0 lam hlam R hR j hj f
        (encode x).1).comp h0).mul
        ((measurable_actual_source_attachment W0 S0 F hF a1 k2 st1 lam hlam S hS k hk q
          (encode x).2).comp h1)
      convert hh.mul hJ using 1
      funext y
      exact congrArg (fun z : ℝ≥0∞=>z*∏e,ENNReal.ofReal (y.val e))
        (actual_candidate_nn_rebase x (d p) a0 a1 (hd0 p) (hd1 p) st0 st1 lam hlam y
          (J0 (firstSourceLengths p.val y)) (J1 (secondSourceLengths p.val y))
          (actual_source_attachment_zero_volume F a0 k1 st0 R hR j hj f _)
          (actual_source_attachment_zero_volume F a1 k2 st1 S hS k hk q _))
    have hpoint (y) : C*I p y=∑v,Gv v y:=by
      have hmodel : fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
          (fun _=>0) (d p) lam y.val=
          ∑v : {v //v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},
            candidateGeometry P G ⟨p,v⟩ (d p) lam y:=by
        let geo:=fun v : Fin (Fintype.card (Vertex p.val)+1)=>
          fixedAmplitude P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
            (fun _=>0) (d p) v lam y.val*
          capProductValue P G (capVertices (roots p.val) v).card
            (capDegrees (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) v)
            (capLengths (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) v y.val)
            (WP.XR (WP.densityY lam))
        change (∑v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0),geo v)=
          ∑v : {v //v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},geo v.val
        exact (Finset.sum_coe_sort _ geo).symm
      dsimp only [I]
      rw [hmodel,ENNReal.ofReal_sum_of_nonneg (fun v _ =>
        candidateGeometry_nonnegative ⟨p,v⟩ (d p) a0 a1 (hd0 p) (hd1 p) st0 st1 lam hlam y)]
      simp only [Gv,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    calc
      _=(∫⁻y,C*I p y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W)):=
        (lintegral_const_mul' C _ (by dsimp [C];exact ENNReal.ofReal_ne_top)).symm
      _=∫⁻y,∑v,Gv v y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W):=
        lintegral_congr hpoint
      _=∑v,∫⁻y,Gv v y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W):=
        lintegral_finsetSum Finset.univ (fun v _=>hm v)
      _=_:=rfl
  rw [←hC]
  change C*(∑p,∫⁻y,I p y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W))=_
  calc
    _=(∑p,C*(∫⁻y,I p y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W))):=
      Finset.mul_sum _ _ _
    _=∑p : {p : SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},∑v : {v //v∈leadingCandidates (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val) (fun _=>0)},
        actualCandidateIntegral P G ⟨p,v⟩ (d p) a0 a1 lam W J0 J1:=
      Finset.sum_congr rfl (fun p _=>hpattern p)
    _=(∑x : LeadingIndex k1 k2,actualCandidateIntegral P G x (d x.1) a0 a1 lam W J0 J1):=
      (Fintype.sum_sigma (fun x : LeadingIndex k1 k2=>actualCandidateIntegral P G x (d x.1) a0 a1 lam W J0 J1)).symm
    _=_:=actual_source_leading_integrals_eq_product W0 S0 F hF (fun x=>d x.1) a0 a1
      (fun x=>hd0 x.1) (fun x=>hd1 x.1) st0 st1 lam hlam W R S hR hS j k hj hk f q

include hF in
theorem actual_planar_model_integrals_le_product {k1 k2 : ℕ}
    (d : (p : {p : SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})→
      Fin (Fintype.card (Vertex p.val)+1)→ℕ)
    (a0 a1 : ℕ)
    (hd0 : ∀p,d p (selectedRoots p.val 0)=a0)
    (hd1 : ∀p,d p (selectedRoots p.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (W R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
    (∑p : {p : SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
      ∫⁻y : PositiveLengths (Fintype.card p.val.Edge),
        ENNReal.ofReal (sourceWPIntegral F 0 a0 k1 st0 (firstSourceLengths p.val y).val
          (firstSourceLengths p.val y).property R hR j hj (positiveTest f)/
          wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths p.val y).val))*
        ENNReal.ofReal (sourceWPIntegral F 0 a1 k2 st1 (secondSourceLengths p.val y).val
          (secondSourceLengths p.val y).property S hS k hk (positiveTest q)/
          wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths p.val y).val))*
        ENNReal.ofReal (fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
          (fun _=>0) (d p) lam y.val)*∏e,ENNReal.ofReal (y.val e)
        ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) W))≤
    (∑i : Fin k1,∫⁻L : PositiveLengths k1,
      ENNReal.ofReal (attachmentDensity P G lam a0 L i
        (sourceWPIntegral F 0 a0 k1 st0 L.val L.property R hR j hj (positiveTest f)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k1 W))*
    (∑i : Fin k2,∫⁻L : PositiveLengths k2,
      ENNReal.ofReal (attachmentDensity P G lam a1 L i
        (sourceWPIntegral F 0 a1 k2 st1 L.val L.property S hS k hk (positiveTest q)))*
        ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox k2 W)) :=
  (actual_planar_model_integrals_eq_product W0 S0 F hF d a0 a1 hd0 hd1 st0 st1
    lam hlam W R S hR hS j k hj hk f q).le

end WP.V5.Stage1.PairSourceLeading
