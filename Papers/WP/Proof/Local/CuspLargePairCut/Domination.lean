import Papers.WP.Proof.Local.CuspLargePairCut.Exterior
import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Kernel
import Papers.WP.Proof.Local.TwoRootJointMatching.Weights
import Papers.WP.Proof.Local.TwoRootKernelUpper.RootDegrees

/-! Actual AH weighted joint reconstruction, using the existing genuine
two-label injection. Both separate physical factorials are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.CuspPairCut
open WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.TwoRootContraction
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- True variable-weight domination for ONE actual root pair. The
normal form is a shared coloured pattern, including original seams.
No tuple fibre or cardinality majorant appears in this AH statement. -/
theorem actual_pair_weight_le_joint_codes_cusp {n r k1 k2:ℕ}
    (D:MulticurveCutData n r) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn:D.ConnectedWithin Finset.univ) (g m:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (hCusp:2*(m+2)<n) (roots:Fin 2→Fin D.components)
    (he:WP.V5.Stage1.PairCutCover.Eligible D m roots)
    (L1:Fin k1≃CarrierSide D (roots 0)) (L2:Fin k2≃CarrierSide D (roots 1))
    (x:PositiveLengths r) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
      rootAverage M D st (roots 1) x q S)≤
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:SlotPattern (k1+k2),∑'J:NormalMatching D (roots 0) (roots 1) p,
        admissibleOrbitalKernel M g m p
          (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).1
          (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).2.1 x f q T S:=by
  have hcd:roots 0≠roots 1:=fun hh=>(by decide:(0:Fin 2)≠1) (he.1 hh)
  have hExt:=eligible_contracted_hasExterior_cusp D roots he hConn hCusp
  have hCover:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=roots 0 ∨ D.edgeVertex (e,b)=roots 1:=by
    intro e
    obtain ⟨b,i,hbi⟩:=he.2.2 e
    refine ⟨b,?_⟩
    fin_cases i
    · exact Or.inl hbi
    · exact Or.inr hbi
  let weight:(Σp:SlotPattern (k1+k2),NormalMatching D (roots 0) (roots 1) p)→ℝ≥0∞:=fun J=>
    admissibleOrbitalKernel M g m J.1
      (completeAllocationMatchingEquiv D (roots 0) (roots 1) J.1 J.2).1
      (completeAllocationMatchingEquiv D (roots 0) (roots 1) J.1 J.2).2.1 x f q T S
  let value:=ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
    rootAverage M D st (roots 1) x q S)
  have hEq (L:Fin k1≃CarrierSide D (roots 0)) (Q:Fin k2≃CarrierSide D (roots 1)):
      weight (allJointMatchingOfLabs D (roots 0) (roots 1) hcd L Q hExt hConn hCover)=value:=by
    exact (actual_pair_weight_eq_admissible W0 Slices M N D st hConn g m hEuler roots he
      _ (allJointMatchingOfLabs D (roots 0) (roots 1) hcd L Q hExt hConn hCover).2
      x f q T S B C hf hq).symm
  have h:=normalized_weighted_joint_matching_sum_le D (roots 0) (roots 1) hcd hExt hConn hCover weight
  simp_rw [hEq] at h
  rw [physical_label_pair_value D (roots 0) (roots 1) L1 L2 value] at h
  simpa only [weight,ENNReal.tsum_sigma'] using h

include W0 Slices N in
/-- Exact independent degree fibres, each with its original k1! k2!.
The complete AH values remain inside the original catalogue. -/
theorem fixed_degree_weight_le_joint_codes_cusp {n r:ℕ}
    (D:MulticurveCutData n r) (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn:D.ConnectedWithin Finset.univ) (g m:ℕ)
    (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
    (hCusp:2*(m+2)<n) (k1 k2:ℕ) (x:PositiveLengths r)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑roots:Fin 2→Fin D.components,
      if WP.V5.Stage1.PairCutCover.Eligible D m roots ∧
        Fintype.card (CarrierSide D (roots 0))=k1 ∧ Fintype.card (CarrierSide D (roots 1))=k2 then
        ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
          rootAverage M D st (roots 1) x q S) else 0)≤
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
      ∑'p:SlotPattern (k1+k2),∑'roots:Fin 2→Fin D.components,
        ∑'J:NormalMatching D (roots 0) (roots 1) p,
          admissibleOrbitalKernel M g m p
            (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).1
            (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).2.1 x f q T S:=by
  calc
    _≤∑roots:Fin 2→Fin D.components,
        ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑'p:SlotPattern (k1+k2),∑'J:NormalMatching D (roots 0) (roots 1) p,
            admissibleOrbitalKernel M g m p
              (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).1
              (completeAllocationMatchingEquiv D (roots 0) (roots 1) p J).2.1 x f q T S:=by
      apply Finset.sum_le_sum
      intro roots _hr
      by_cases he:WP.V5.Stage1.PairCutCover.Eligible D m roots ∧
          Fintype.card (CarrierSide D (roots 0))=k1 ∧ Fintype.card (CarrierSide D (roots 1))=k2
      · rw [ite_eq_left he]
        let L1:Fin k1≃CarrierSide D (roots 0):=(Fintype.equivFinOfCardEq he.2.1).symm
        let L2:Fin k2≃CarrierSide D (roots 1):=(Fintype.equivFinOfCardEq he.2.2).symm
        exact actual_pair_weight_le_joint_codes_cusp W0 Slices M N D st hConn g m hEuler hCusp
          roots he.1 L1 L2 x f q T S B C hf hq
      · rw [ite_eq_right he]
        exact zero_le
    _=_:=by
      rw [←tsum_fintype (L:=.unconditional _),ENNReal.tsum_mul_left,ENNReal.tsum_comm]

end WP.V5.CuspPairCut
