import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorPortIntegral
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorMass

/-! The entire modified root distribution as a pushforward of the full product inputs. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot RootForestAddresses
open scoped ENNReal

theorem lintegral_authorCell_attach (S : ClassicalSpineSource FixedCutProduct.halfType)
    (s : Shape) (F : RootInfiniteSeed → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ d, ∫⁻ z, F z ∂attach S d ∂authorCell s) = (s.numLeaves : ℝ≥0∞)⁻¹ *
      ∑ i : LeafNodeIndex s, ∫⁻ x, ∫⁻ f, ∫⁻ v, F (graftSeed s x i f v) ∂S.probability
        ∂(Measure.pi (fun _ : LeafNodeIndex s => criticalTreeMeasure (Real.pi / 2)))
        ∂patchCellMeasure (redPatch s) := by
  let g := fun (i : LeafNodeIndex s) (x : Coordinates s) =>
    ∫⁻ z, F z ∂attachAt S ⟨incomingRedPatch s,x⟩ ((blackNodeEquiv s).symm i)
  have hg (i : LeafNodeIndex s) : Measurable (g i) :=
    (Measure.measurable_lintegral hF).comp
      (measurable_attachAt_section S (incomingRedPatch s) ((blackNodeEquiv s).symm i))
  have hm : Measurable (fun d => ∫⁻ z, F z ∂attach S d) :=
    (Measure.measurable_lintegral hF).comp (measurable_attach S)
  have hi : Measurable (fun x : Coordinates s => (⟨redPatch s,x⟩ : RootBlobSeed)) :=
    WP.V5.BC.measurable_sigma_inclusion (redPatch s)
  refine (lintegral_map hm hi).trans ?_
  refine (lintegral_congr (fun x => lintegral_attach_leaf_sum S s x F hF)).trans ?_
  refine (lintegral_const_mul _ (Finset.measurable_fun_sum Finset.univ (fun i _ => hg i))).trans ?_
  apply congrArg
  refine (lintegral_finsetSum Finset.univ (fun i _ => hg i)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_congr (fun x => lintegral_attachAt_leaf S s x i F hF)

theorem sourceSeedLaw_sourceGraft (S : ClassicalSpineSource FixedCutProduct.halfType) :
    (sourceSeedLaw S).map sourceGraft = authorModifiedRootLaw S := by
  apply Measure.ext_of_lintegral
  intro F hF
  refine (lintegral_map hF measurable_sourceGraft).trans ?_
  refine (lintegral_sourceSeedLaw S _ (hF.comp measurable_sourceGraft)).trans ?_
  rw [authorModifiedRootLaw,
    Measure.lintegral_bind (measurable_attach S).aemeasurable hF.aemeasurable,
    authorRootMeasure, lintegral_smul_measure, smul_eq_mul]
  apply congrArg
  rw [authorRootRaw, lintegral_sum_measure]
  apply tsum_congr
  intro s
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_authorCell_attach S s F hF,
    ENNReal.ofReal_pow ordinaryQ_pos.le, mul_assoc, mul_left_comm,
    ← mul_assoc (s.numLeaves : ℝ≥0∞)]
  have hn : 0 < s.numLeaves := by rw [BinaryTree.numLeaves_eq_numNodes_succ]; omega
  rw [ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (by finiteness), one_mul]
  rfl

theorem sourceSeedLaw_probability (S : ClassicalSpineSource FixedCutProduct.halfType) :
    IsProbabilityMeasure (sourceSeedLaw S) := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  constructor
  rw [← lintegral_one, lintegral_sourceSeedLaw S _ measurable_const]
  refine Eq.trans ?_ (ENNReal.inv_mul_cancel authorRootRaw_pos.ne' authorRootRaw_lt_top.ne)
  apply congrArg
  rw [authorRootRaw, Measure.sum_apply _ MeasurableSet.univ]
  apply tsum_congr
  intro s
  have hc : Fintype.card (LeafNodeIndex s) = s.numLeaves := by
    rw [← Nat.card_eq_fintype_card, leafNodeIndex_card]
  simp only [lintegral_const, one_mul, measure_univ, Finset.sum_const, Finset.card_univ,
    hc, nsmul_eq_mul, Measure.smul_apply, smul_eq_mul, authorCell_volume,
    ENNReal.ofReal_pow ordinaryQ_pos.le]
  change _ * (_ * patchAngularVolume _) = _
  ac_rfl

end WP.V5.Brownian.BC.P0AuthorRebase
