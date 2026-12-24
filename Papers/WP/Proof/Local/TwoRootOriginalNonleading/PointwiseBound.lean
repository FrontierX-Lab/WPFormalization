import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Kernel
import Papers.WP.Proof.Local.TwoRootKernelUpper.Integrated

/-! A fixed pair of ORIGINAL physical root degrees is dominated by the
same joint-code sum, retaining both slot factorials and actual WP values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelUpper
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.PairWPProduct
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

/-- Integrate the nonleading finite fibre sum and partition by both actual
root degrees. The existing arbitrary-weight degree identity carries the
nonleading mask without another labelling count. -/
theorem nonleading_pairObservable_degree_partition {n r : ℕ}
    (D : MulticurveCutData n r) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (M : ℕ) (x : PositiveLengths r) (R S : ℝ) (j k : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f)
    (q : (Fin k → PSL2) → ℝ≥0∞) (hq : Measurable q) :
    (∫⁻ Y : PieceTuple (G := G) D x.val,
      OrderedPairCut.nonleadingPairObservable W0 S0 D st M R S j k f hf q hq ⟨x,Y⟩
        ∂pieceWP (G := G) D x.val) =
      ∑ k1 ∈ Finset.range (M+3), ∑ k2 ∈ Finset.range (M+3),
        ∑ rho : Fin 2 → Fin D.components,
          if OrderedPairCut.NonleadingPairEligible D M rho ∧
            Fintype.card (CarrierSide D (rho 0)) = k1 ∧
            Fintype.card (CarrierSide D (rho 1)) = k2 then
            (∫⁻ Y : PieceTuple (G := G) D x.val,
              componentFibre W0 S0 D st R j f hf (rho 0) ⟨x,Y⟩ *
                componentFibre W0 S0 D st S k q hq (rho 1) ⟨x,Y⟩
                  ∂pieceWP (G := G) D x.val) else 0 := by
  let V (rho : Fin 2 → Fin D.components) (Y : PieceTuple (G := G) D x.val) :=
    componentFibre W0 S0 D st R j f hf (rho 0) ⟨x,Y⟩ *
      componentFibre W0 S0 D st S k q hq (rho 1) ⟨x,Y⟩
  let weight (rho : Fin 2 → Fin D.components) :=
    if cutAllocationLeading D {rho 0, rho 1} then 0
    else ∫⁻ Y, V rho Y ∂pieceWP (G := G) D x.val
  have hV (rho : Fin 2 → Fin D.components) : Measurable (V rho) :=
    ((measurable_componentSliceFibre W0 S0 D st R j f hf x (rho 0)).comp
      (measurable_pi_apply (rho 0))).mul
        ((measurable_componentSliceFibre W0 S0 D st S k q hq x (rho 1)).comp
          (measurable_pi_apply (rho 1)))
  unfold OrderedPairCut.nonleadingPairObservable
  change (∫⁻ Y, ∑ rho : Fin 2 → Fin D.components,
    if OrderedPairCut.NonleadingPairEligible D M rho then V rho Y else 0
      ∂pieceWP (G := G) D x.val) = _
  rw [lintegral_finsetSum _ (fun rho _ => ?_)]
  · calc
      _ = ∑ rho : Fin 2 → Fin D.components,
          if PairCutCover.Eligible D M rho then weight rho else 0 := by
        apply Finset.sum_congr rfl
        intro rho _
        by_cases he : PairCutCover.Eligible D M rho <;>
          by_cases hl : cutAllocationLeading D {rho 0, rho 1} <;>
          simp [OrderedPairCut.NonleadingPairEligible, weight, he, hl]
      _ = _ := by
        rw [eligible_weight_degree_partition]
        apply Finset.sum_congr rfl
        intro k1 _
        apply Finset.sum_congr rfl
        intro k2 _
        apply Finset.sum_congr rfl
        intro rho _
        by_cases he : PairCutCover.Eligible D M rho <;>
          by_cases hl : cutAllocationLeading D {rho 0, rho 1} <;>
          simp [OrderedPairCut.NonleadingPairEligible, weight, V, he, hl]
  · by_cases he : OrderedPairCut.NonleadingPairEligible D M rho
    · simpa only [ite_eq_left he] using (hV rho)
    · simp only [ite_eq_right he]
      exact measurable_const

include hF in
/-- Fixed actual degree fibre, no chosen-root invariance premise and no
extra count bound. Roots outside that fibre contribute zero. -/
theorem fixed_degree_nonleading_WP_le_joint_codes {n r : ℕ}
    (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ) (g M : ℕ)
    (hEuler : (∑v : Fin D.components,D.genus v)+r+1=g+D.components)
    (hLarge : 2*(M+2)<g) (k1 k2 : ℕ) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑rho : Fin 2→Fin D.components,
      if OrderedPairCut.NonleadingPairEligible D M rho ∧
        Fintype.card (CarrierSide D (rho 0))=k1 ∧ Fintype.card (CarrierSide D (rho 1))=k2 then
        (∫⁻Y : PieceTuple (G:=G) D x.val,
          componentFibre W0 S0 D st R j (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
            (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
          componentFibre W0 S0 D st S k (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
            (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
            ∂pieceWP (G:=G) D x.val) else 0)≤
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑'p : SlotPattern (k1+k2),∑'rho : Fin 2→Fin D.components,
          ∑'N : NormalMatching D (rho 0) (rho 1) p,
            nonleadingAllocationKernel F g M p
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).1
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).2.1
              x R S hR hS j k hj hk f q:=by
  calc
    _≤∑rho : Fin 2→Fin D.components,
        ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          (∑'p : SlotPattern (k1+k2),∑'N : NormalMatching D (rho 0) (rho 1) p,
            nonleadingAllocationKernel F g M p
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).1
              (completeAllocationMatchingEquiv D (rho 0) (rho 1) p N).2.1
              x R S hR hS j k hj hk f q):=by
      apply Finset.sum_le_sum
      intro rho _hr
      by_cases he : OrderedPairCut.NonleadingPairEligible D M rho ∧
          Fintype.card (CarrierSide D (rho 0))=k1 ∧ Fintype.card (CarrierSide D (rho 1))=k2
      · rw [ite_eq_left he]
        let L1 : Fin k1≃CarrierSide D (rho 0):=(Fintype.equivFinOfCardEq he.2.1).symm
        let L2 : Fin k2≃CarrierSide D (rho 1):=(Fintype.equivFinOfCardEq he.2.2).symm
        exact actual_nonleading_WP_le_joint_kernel W0 S0 F hF D st hConn g M hEuler hLarge rho he.1
          L1 L2 x R S hR hS j k hj hk f q
      · rw [ite_eq_right he]
        exact zero_le
    _=_:=by
      rw [←tsum_fintype (L:=.unconditional _),ENNReal.tsum_mul_left,ENNReal.tsum_comm]

include hF in
/-- Fixed-degree ORIGINAL actual root-pair WP catalogue is bounded by one
independent joint allocation kernel with coefficient exactly ONE. Both
separate slot factorials remain explicit; no small-vertex prefix is assumed. -/
theorem fixed_degree_nonleading_catalogue_WP_le_kernel (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (hLarge : 2*(M+2)<g) (k1 k2 : ℕ) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∑rho : Fin 2→Fin (T.cut o).components,
        if OrderedPairCut.NonleadingPairEligible (T.cut o) M rho ∧
          Fintype.card (CarrierSide (T.cut o) (rho 0))=k1 ∧
          Fintype.card (CarrierSide (T.cut o) (rho 1))=k2 then
          (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
            componentFibre W0 S0 (T.cut o) (T.cut_stable o) R j
              (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
              (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal (rho 0) ⟨x,Y⟩*
            componentFibre W0 S0 (T.cut o) (T.cut_stable o) S k
              (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
              (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal (rho 1) ⟨x,Y⟩
              ∂pieceWP (G:=G) (T.cut o) x.val) else 0))≤
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑'p : SlotPattern (k1+k2),
          ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
            (Fin n→Fin (Fintype.card (Vertex p)+1)),∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
          nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q:=by
  calc
    _≤∑o : T.Orbit g n r,T.coefficient o*
        (((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          ∑'p : SlotPattern (k1+k2),∑'rho : Fin 2→Fin (T.cut o).components,
            ∑'N : NormalMatching (T.cut o) (rho 0) (rho 1) p,
              nonleadingAllocationKernel F g M p
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1
                x R S hR hS j k hj hk f q):=by
      apply Finset.sum_le_sum
      intro o _ho
      apply mul_le_mul' le_rfl
      exact fixed_degree_nonleading_WP_le_joint_codes W0 S0 F hF (T.cut o) (T.cut_stable o)
        (T.cut_connected o) g M (T.cut_euler o) hLarge k1 k2 x R S hR hS j k hj hk f q
    _=(((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ∑'p : SlotPattern (k1+k2),∑o : T.Orbit g n r,T.coefficient o*
          (∑'rho : Fin 2→Fin (T.cut o).components,
            ∑'N : NormalMatching (T.cut o) (rho 0) (rho 1) p,
              nonleadingAllocationKernel F g M p
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).1
                (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p N).2.1
                x R S hR hS j k hj hk f q)):=by
      rw [←tsum_fintype (L:=.unconditional _)]
      conv_lhs=>arg 1;intro o;rw [mul_left_comm]
      rw [ENNReal.tsum_mul_left]
      congr 1
      conv_lhs=>arg 1;intro o;rw [←ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      simp only [tsum_fintype]
    _≤_:=by
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases h3 : 3≤Fintype.card (Vertex p)+1
      · exact actual_pooled_code_catalogue_le T p h3
          (fun a e=>nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q)
      · have hz (a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
            (Fin n→Fin (Fintype.card (Vertex p)+1))) (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) :
            nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q=0:=by
          by_contra hne
          apply h3 (admissible_kernel_nonzero_components_ge_three p e F g M hLarge a x
            R S hR hS j k hj hk f q ?_)
          intro ha
          exact hne (by simp [nonleadingAllocationKernel, ha])
        simp only [hz,tsum_zero,mul_zero,Finset.sum_const_zero,le_refl]

include hF in
/-- ORIGINAL actual catalogue pair functional is bounded by the joint
independent admissible kernels. The TWO slot factorials and finite degree
boxes are exact; no orbit-count or independent pattern product is used. -/
theorem actual_catalogue_nonleading_WP_le_joint_kernels (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (hLarge : 2*(M+2)<g) (x : PositiveLengths r)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑o : T.Orbit g n r,T.coefficient o*
      (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.nonleadingPairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
          ∂pieceWP (G:=G) (T.cut o) x.val))≤
      ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
        ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          ∑'p : SlotPattern (k1+k2),
            ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
              (Fin n→Fin (Fintype.card (Vertex p)+1)),
              ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q:=by
  simp_rw [nonleading_pairObservable_degree_partition,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k1 _hk1
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k2 _hk2
  simpa only [Finset.mul_sum] using
    fixed_degree_nonleading_catalogue_WP_le_kernel W0 S0 F hF T g n r M hLarge k1 k2 x
      R S hR hS j k hj hk f q

end WP.V5.Stage1.PairKernelUpper
