import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Measurable
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Volume

/-! ORIGINAL ambient nonsimple product to actual shared-pattern AH
allocation integrals. All geometric choices are internal to existing true
producers. Both k! factors, r!, full-I and ONE Jacobian are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointKernel
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.OrbitalPartition WP.V5.NSSecond WP.V5.Stage1
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Integrate the actual coefficient-one joint dictionary with genuine
Tonelli regularity. No WP L1 assumption is supplied for the orbital sum. -/
theorem actual_catalogue_integral_le_joint_kernels
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hLarge:2*(m+2)<g)
    (W:ℝ) (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∫⁻x:PositiveLengths r,
      (∑o:Top.Orbit g n r,Top.coefficient o*
        ∑roots:Fin 2→Fin (Top.cut o).components,
          if PairCutCover.Eligible (Top.cut o) m roots then
            ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))≤
      ∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
        ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
          ∑'p:SlotPattern (k1+k2),
            ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
              ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                ∫⁻x:PositiveLengths r,admissibleOrbitalKernel M g m p a e x f q T S*
                  ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W):=by
  have hJ:Measurable (fun x:PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm(k1 k2:ℕ):Measurable (fun x:PositiveLengths r=>
      (∑'p:SlotPattern (k1+k2),
        ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
          ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
            admissibleOrbitalKernel M g m p a e x f q T S)*∏i,ENNReal.ofReal (x.val i)):=
    (Measurable.tsum (fun p=>Measurable.tsum (fun a=>Measurable.tsum (fun e=>
      measurable_admissible_orbital_kernel W0 Slices M N g m p a e f q T S B C hf hq)))).mul hJ
  have hmc(k1 k2:ℕ):Measurable (fun x:PositiveLengths r=>
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ((∑'p:SlotPattern (k1+k2),
          ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              admissibleOrbitalKernel M g m p a e x f q T S)*∏i,ENNReal.ofReal (x.val i))):=
    measurable_const.mul (hm k1 k2)
  have hm2(k1:ℕ):Measurable (fun x:PositiveLengths r=>
      ∑k2∈Finset.range (m+3),((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
        ((∑'p:SlotPattern (k1+k2),
          ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
              admissibleOrbitalKernel M g m p a e x f q T S)*∏i,ENNReal.ofReal (x.val i))):=
    Finset.measurable_sum _ (fun k2 _=>hmc k1 k2)
  calc
    _≤∫⁻x:PositiveLengths r,
        (∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
          ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
            ∑'p:SlotPattern (k1+k2),
              ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
                ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                  admissibleOrbitalKernel M g m p a e x f q T S)*∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply lintegral_mono
      intro x
      exact mul_le_mul' (actual_catalogue_weight_le_joint_kernels W0 Slices M N Top g n r m
        hLarge x f q T S B C hf hq) le_rfl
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
      exact integral_orbital_joint_sum W0 Slices M N g m W f q T S B C hf hq

include W0 Slices N in
/-- The actual outer cut sum equals the integral of its once-only
catalogue. This is the finite NN exchange needed by the original WP upper. -/
theorem actual_catalogue_integral_eq
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (W:ℝ)
    (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∑o:Top.Orbit g n r,Top.coefficient o*
      ∫⁻x:PositiveLengths r,
        (∑roots:Fin 2→Fin (Top.cut o).components,
          if PairCutCover.Eligible (Top.cut o) m roots then
            ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)*
          ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
    (∫⁻x:PositiveLengths r,
      (∑o:Top.Orbit g n r,Top.coefficient o*
        ∑roots:Fin 2→Fin (Top.cut o).components,
          if PairCutCover.Eligible (Top.cut o) m roots then
            ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
  have hJ:Measurable (fun x:PositiveLengths r=>∏i,ENNReal.ofReal (x.val i)):=
    Finset.measurable_prod _ (fun i _=>((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hm(o:Top.Orbit g n r):Measurable (fun x:PositiveLengths r=>
      (∑roots:Fin 2→Fin (Top.cut o).components,
        if PairCutCover.Eligible (Top.cut o) m roots then
          ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
            rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)*
        ∏i,ENNReal.ofReal (x.val i)):=
    (measurable_eligible_pair_sum W0 Slices M N _ (Top.cut_stable o) m f q T S B C hf hq).mul hJ
  have hdist(v:Top.Orbit g n r→ℝ≥0∞)(z:ℝ≥0∞):
      (∑o,Top.coefficient o*v o)*z=∑o,Top.coefficient o*(v o*z):=by
    simp only [Finset.sum_mul,mul_assoc]
  simp_rw [hdist]
  rw [lintegral_finsetSum _ (fun o _=>(hm o).const_mul (Top.coefficient o))]
  apply Finset.sum_congr rfl
  intro o _ho
  exact (lintegral_const_mul _ (hm o)).symm

include W0 Slices N in
/-- ORIGINAL unbased NS product to the complete shared-pattern actual
AH allocation integral. The all-positive repetition weights, original
cusps, seams and ordered roots are retained; overlap is the original
literal geodesic-pair term. No desired moment/variance field is introduced. -/
theorem original_nonsimple_wp_product_le_joint_allocations
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)
    (T:ℝ) (hg3:3≤g) (hLarge:2*(JointTopology.eulerCap (4*T)+2)<g)
    (f q:ℝ→ℝ) (B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q T C)
    (hfn:∀x,0≤f x) (hqn:∀x,0≤q x):
    (∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T*
      nonsimpleOrbital (A.model g n X) q T) ∂G.wpMeasure g n (fun _=>0))≤
    (∑r∈Finset.range (2*(JointTopology.eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑k1∈Finset.range (JointTopology.eulerCap (4*T)+3),
        ∑k2∈Finset.range (JointTopology.eulerCap (4*T)+3),
          ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
            ∑'p:SlotPattern (k1+k2),
              ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
                ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                  ∫⁻x:PositiveLengths r,
                    admissibleOrbitalKernel M g (JointTopology.eulerCap (4*T)) p a e x f q T T*
                      ∏i,ENNReal.ofReal (x.val i)
                        ∂positiveLengthMeasure.restrict (physicalBox r (2*T)))+
      ∫⁻X,ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|
        ∂G.wpMeasure g n (fun _=>0):=by
  have hu:=AHPairWindows.original_nonsimple_wp_two_root_volume_upper A hc W0 Slices M N Top
    hg T hg3 f q B C hf hq hfn hqn
  apply hu.trans
  apply add_le_add _ le_rfl
  apply Finset.sum_le_sum
  intro r _hr
  apply mul_le_mul' le_rfl
  exact (actual_catalogue_integral_eq W0 Slices M N Top g n r (JointTopology.eulerCap (4*T))
    (2*T) f q T T B C hf hq).le.trans
      (actual_catalogue_integral_le_joint_kernels W0 Slices M N Top g n r
        (JointTopology.eulerCap (4*T)) hLarge (2*T) f q T T B C hf hq)

end WP.V5.AHJointKernel
