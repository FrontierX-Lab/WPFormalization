import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.ExactCatalogue
import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Integrated
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.ExactWP
import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Actual

/-! Exact original Huang two-root cut integral in finite allocation coordinates. -/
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
open WP.V5.AHPairWindows
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Integrate the original coefficient-one catalogue identity on the physical lengths. -/
theorem actual_catalogue_integral_eq_joint_kernels
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n r m:ℕ) (hLarge:2*(m+2)<g)
    (W:ℝ) (f q:ℝ→ℝ) (T S B C:ℝ) (hf:HuangTest f T B) (hq:HuangTest q S C):
    (∫⁻x:PositiveLengths r,
      (∑o:Top.Orbit g n r,Top.coefficient o*
        ∑roots:Fin 2→Fin (Top.cut o).components,
          if PairCutCover.Eligible (Top.cut o) m roots then
            ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q S) else 0)*
        ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W))=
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
    _=∫⁻x:PositiveLengths r,
        (∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
          ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
            ∑'p:SlotPattern (k1+k2),
              ∑'a:(Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
                ∑'e:Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
                  admissibleOrbitalKernel M g m p a e x f q T S)*∏i,ENNReal.ofReal (x.val i)
                    ∂positiveLengthMeasure.restrict (physicalBox r W):=by
      apply lintegral_congr
      intro x
      rw [actual_catalogue_weight_eq_joint_kernels W0 Slices M N Top g n r m hLarge x f q T S B C hf hq]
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
/-- The actual disjoint Huang volume equals its finite two-root type
allocation sum. The finite parent genus threshold excludes empty exterior. -/
theorem original_huang_disjoint_cut_volume_eq_joint_types
    (Top : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ)
    (f q : ℝ→ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C)
    (hfn : ∀t,0≤f t) (hqn : ∀t,0≤q t)
    (hLarge : 2*(WP.V5.Stage1.JointTopology.eulerCap (4*T)+2)<g) :
    let m := WP.V5.Stage1.JointTopology.eulerCap (4*T)
    originalHuangDisjointCutVolume M Top g n f q T =
    ∑k1∈Finset.range (m+3),∑k2∈Finset.range (m+3),
      ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹ *
        ∑p:SlotPattern (k1+k2),
          if (twoRootSkeleton p (Equiv.refl _)).Connected then
            ∑t:(Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
              ∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
                WP.V5.AHJointAllocation.typeKernel M g m (n:=n) p t x f q T T *
                  ∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) (2*T))
          else 0 := by
  intro m
  rw [←WP.V5.AHJointAllocation.ordered_allocations_eq_finite_joint_types W0 Slices M N
    g n m (2*T) f q T T B C hf hq hfn hqn]
  unfold originalHuangDisjointCutVolume
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  exact (actual_catalogue_integral_eq W0 Slices M N Top g n r m (2*T) f q T T B C hf hq).trans
    (actual_catalogue_integral_eq_joint_kernels W0 Slices M N Top g n r m hLarge (2*T) f q T T B C hf hq)

end WP.V5.AHJointKernel
