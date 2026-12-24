import Papers.WP.Proof.Local.TwoRootOriginalNonleading.PointwiseBound
import Papers.WP.Proof.Local.TwoRootKernelLimit.RankCatalogue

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
namespace WP.V5.Stage1.PairKernelUpper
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

open WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton

include hF in
/-- The discrete nonleading cutoff preserves the actual admissible kernel's
measurability on the physical edge vector. -/
theorem measurable_nonleading_allocation_kernel (g M : ℕ) {n r k1 k2 : ℕ}
    (p : SlotPattern (k1 + k2))
    (a : (Fin (Fintype.card (Vertex p) + 1) → ℕ) × (Fin n → Fin (Fintype.card (Vertex p) + 1)))
    (e : Fin r ≃ Fin (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    Measurable (fun x => nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q) := by
  unfold nonleadingAllocationKernel
  by_cases hLead : cutAllocationLeading ((twoRootSkeleton p e).cutData a.1 a.2)
      {selectedRoots p 0, selectedRoots p 1}
  · simp only [ite_eq_left hLead]
    exact measurable_const
  · simp only [ite_eq_right hLead]
    exact measurable_admissible_positive_kernel W0 S0 F hF g M p a e R S hR hS j k hj hk f q

include hF in
/-- Genuine Tonelli for the original TWO-root independent kernel. Every
physical variable and its single twist Jacobian are unchanged; actual
source Borel regularity is proved upstream rather than assumed here. -/
theorem integral_nonleading_joint_kernel_sum (g M : ℕ) {n r k1 k2 : ℕ}
    (W : ℝ) (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∫⁻x : PositiveLengths r,
      (∑'p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
          (Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q)*
              ∏i,ENNReal.ofReal (x.val i)
                ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑'p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
          (Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x : PositiveLengths r,
              nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
                ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  have hJ : Measurable (fun x : PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm (p : SlotPattern (k1+k2))
      (a : (Fin (Fintype.card (Vertex p)+1)→ℕ) × (Fin n→Fin (Fintype.card (Vertex p)+1)))
      (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p))) :
      Measurable (fun x : PositiveLengths r=>
        nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
          ∏i,ENNReal.ofReal (x.val i)):=
    (measurable_nonleading_allocation_kernel W0 S0 F hF g M p a e R S hR hS j k hj hk f q).mul hJ
  simp_rw [←ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun p=>(Measurable.tsum
    (fun a=>Measurable.tsum (fun e=>hm p a e))).aemeasurable)]
  apply tsum_congr
  intro p
  rw [lintegral_tsum (fun a=>(Measurable.tsum (fun e=>hm p a e)).aemeasurable)]
  apply tsum_congr
  intro a
  exact lintegral_tsum (fun e=>(hm p a e).aemeasurable)

include hF in
/-- ORIGINAL actual catalogue integrated against the original physical
length/twist box is dominated with coefficient exactly ONE. Both actual
root slot factorials and all finite root degrees are retained. -/
theorem actual_catalogue_nonleading_integral_le_joint_kernels (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r M : ℕ) (hLarge : 2*(M+2)<g) (W R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (hj : 0<j) (hk : 0<k) (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∫⁻x : PositiveLengths r,(∑o : T.Orbit g n r,T.coefficient o*
      (∫⁻Y : PieceTuple (G:=G) (T.cut o) x.val,
        OrderedPairCut.nonleadingPairObservable W0 S0 (T.cut o) (T.cut_stable o) M R S j k
          (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
          (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
          (fun a=>ENNReal.ofReal (extendWindowTest q.val a))
          (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
            ∂pieceWP (G:=G) (T.cut o) x.val))*∏i,ENNReal.ofReal (x.val i)
              ∂positiveLengthMeasure.restrict (physicalBox r W))≤
      ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
        ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
          ∑'p : SlotPattern (k1+k2),
            ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
              (Fin n→Fin (Fintype.card (Vertex p)+1)),
              ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                ∫⁻x : PositiveLengths r,
                  nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q*
                    ∏i,ENNReal.ofReal (x.val i)
                      ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  have hJ : Measurable (fun x : PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm (k1 k2 : ℕ) : Measurable (fun x : PositiveLengths r=>
      (∑'p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
          (Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q)*
              ∏i,ENNReal.ofReal (x.val i)):=
    (Measurable.tsum (fun p=>Measurable.tsum
      (fun a=>Measurable.tsum (fun e=>
        measurable_nonleading_allocation_kernel W0 S0 F hF g M p a e R S hR hS j k hj hk f q)))).mul hJ
  have hmc (k1 k2 : ℕ) : Measurable (fun x : PositiveLengths r=>
      ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ((∑'p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
          (Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q)*
              ∏i,ENNReal.ofReal (x.val i))):=measurable_const.mul (hm k1 k2)
  have hm2 (k1 : ℕ) : Measurable (fun x : PositiveLengths r=>
      ∑k2∈Finset.range (M+3),((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
        ((∑'p : SlotPattern (k1+k2),
        ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
          (Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q)*
              ∏i,ENNReal.ofReal (x.val i))):=Finset.measurable_sum _ (fun k2 _=>hmc k1 k2)
  calc
    _≤∫⁻x : PositiveLengths r,
        (∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
          ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
            ∑'p : SlotPattern (k1+k2),
              ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ) ×
                (Fin n→Fin (Fintype.card (Vertex p)+1)),
                ∑'e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                  nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q)*
                    ∏i,ENNReal.ofReal (x.val i)
                      ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply lintegral_mono
      intro x
      exact mul_le_mul' (actual_catalogue_nonleading_WP_le_joint_kernels W0 S0 F hF T g n r M hLarge x
        R S hR hS j k hj hk f q) le_rfl
    _=_:=by
      simp_rw [Finset.sum_mul,mul_assoc]
      rw [lintegral_finsetSum _ (fun k1 _=>hm2 k1)]
      apply Finset.sum_congr rfl
      intro k1 _hk1
      rw [lintegral_finsetSum _ (fun k2 _=>hmc k1 k2)]
      apply Finset.sum_congr rfl
      intro k2 _hk2
      rw [lintegral_const_mul _ (hm k1 k2)]
      congr 1
      exact integral_nonleading_joint_kernel_sum W0 S0 F hF g M W R S hR hS j k hj hk f q

end WP.V5.Stage1.PairKernelUpper
