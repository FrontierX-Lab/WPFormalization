import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Physical
import Papers.WP.Proof.Local.ActualOrbitalExpanded.Measurable

/-! Joint Borel regularity of the SAME two actual AH averages. The sole
first-root source regularity is reused, including repeated seam lengths. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalExpanded
open WP.V5.CutEdgeReindex
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
theorem measurable_pair_weight {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (c d:Fin D.components) (f q:ℝ→ℝ) (T S B C:ℝ)
    (hf:HuangTest f T B) (hq:HuangTest q S C):
    Measurable (fun x:PositiveLengths r=>ENNReal.ofReal
      (D.volumeProduct G x.val*rootAverage M D st c x f T*rootAverage M D st d x q S)):=
  (((measurable_volumeProduct D st).mul (measurable_rootAverage W0 Slices M N D st c f T B hf)).mul
    (measurable_rootAverage W0 Slices M N D st d q S C hq)).ennreal_ofReal

include W0 Slices N in
theorem measurable_eligible_pair_sum {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) (m:ℕ)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    Measurable (fun x:PositiveLengths r=>∑roots:Fin 2→Fin D.components,
      if WP.V5.Stage1.PairCutCover.Eligible D m roots then
        ENNReal.ofReal (D.volumeProduct G x.val*rootAverage M D st (roots 0) x f T*
          rootAverage M D st (roots 1) x q S) else 0):=by
  apply Finset.measurable_sum
  intro roots _h
  split_ifs
  · exact measurable_pair_weight W0 Slices M N D st (roots 0) (roots 1) f q T S B C hf hq
  · exact measurable_const

include W0 Slices N in
theorem measurable_independent_orbital_kernel {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    Measurable (fun x:PositiveLengths r=>independentOrbitalKernel M p a e x f q T S):=by
  unfold independentOrbitalKernel
  dsimp only
  split_ifs with st
  · exact measurable_pair_weight W0 Slices M N _ st _ _ f q T S B C hf hq
  · exact measurable_const

include W0 Slices N in
theorem measurable_admissible_orbital_kernel (g m:ℕ) {n r k1 k2:ℕ}
    (p:SlotPattern (k1+k2))
    (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
    (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    Measurable (fun x:PositiveLengths r=>admissibleOrbitalKernel M g m p a e x f q T S):=by
  unfold admissibleOrbitalKernel
  split_ifs
  · exact measurable_independent_orbital_kernel W0 Slices M N p a e f q T S B C hf hq
  · exact measurable_const

include W0 Slices N in
/-- Genuine Tonelli for all original genus/cusp arrays and full edge
orderings, with the ONE actual physical twist Jacobian. -/
theorem integral_orbital_joint_sum (g m:ℕ) {n r k1 k2:ℕ}
    (W:ℝ) (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∫⁻x:PositiveLengths r,
      (∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            admissibleOrbitalKernel M g m p a e x f q T S)*
              ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
      ∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            ∫⁻x:PositiveLengths r,admissibleOrbitalKernel M g m p a e x f q T S*
              ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  have hJ:Measurable (fun x:PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm(p:SlotPattern (k1+k2))
      (a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)))
      (e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p))):
      Measurable (fun x:PositiveLengths r=>admissibleOrbitalKernel M g m p a e x f q T S*
        ∏i,ENNReal.ofReal (x.val i)):=
    (measurable_admissible_orbital_kernel W0 Slices M N g m p a e f q T S B C hf hq).mul hJ
  simp_rw [←ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun p=>(Measurable.tsum (fun a=>Measurable.tsum (fun e=>hm p a e))).aemeasurable)]
  apply tsum_congr
  intro p
  rw [lintegral_tsum (fun a=>(Measurable.tsum (fun e=>hm p a e)).aemeasurable)]
  apply tsum_congr
  intro a
  exact lintegral_tsum (fun e=>(hm p a e).aemeasurable)

end WP.V5.AHJointKernel
