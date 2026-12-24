import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.SignedDense
import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.NonleadingDense
import Papers.WP.Proof.Spectral.Huang.ActualJointKernel.Physical

/-! The actual Huang cut volume split by the original leading criterion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace WP.V5.AHPairWindows
open WP WP.External WP.Critical WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.Stage1 WP.V5.Stage1.JointTopology WP.V5.AHJointKernel
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PairEdges

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource Slices M) (Top : MulticurveTopology.{u,v,w,z} G H)

/-- Restrict the original disjoint two-root volume to the given intrinsic stratum. -/
def originalHuangDisjointCutStratumVolume (leading : Bool)
    (g n : ℕ) (f q : ℝ → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ∑r∈Finset.range (2*(eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
    ∑o:Top.Orbit g n r,((Top.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
      ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤2*T},
        (∑roots:Fin 2→Fin (Top.cut o).components,
          if PairCutCover.Eligible (Top.cut o) (eulerCap (4*T)) roots ∧
              (cutAllocationLeading (Top.cut o) {roots 0,roots 1} ↔ leading = true) then
            ENNReal.ofReal ((Top.cut o).volumeProduct G x.val*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T*
              rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0)*
          ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure

include W0 Slices N in
private theorem measurable_cut_stratum_density {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀c, WP.Stable (D.genus c) (D.boundaryCount c))
    (L : Bool) (m : ℕ) (f q : ℝ → ℝ) (T B C : ℝ)
    (hf : HuangTest f T B) (hq : HuangTest q T C) :
    Measurable (fun x : PositiveLengths r =>
      ∑ roots : Fin 2 → Fin D.components,
        if PairCutCover.Eligible D m roots ∧ (cutAllocationLeading D {roots 0,roots 1} ↔ L = true) then
          ENNReal.ofReal (D.volumeProduct G x.val * rootAverage M D st (roots 0) x f T *
            rootAverage M D st (roots 1) x q T) else 0) := by
  apply Finset.measurable_sum
  intro roots _
  split_ifs
  · exact measurable_pair_weight W0 Slices M N D st (roots 0) (roots 1) f q T T B C hf hq
  · exact measurable_const

include W0 Slices N in
/-- The two guarded terms split the same original physical WP cut integral exactly. -/
theorem original_huang_disjoint_cut_volume_partition
    (g n : ℕ) (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    originalHuangDisjointCutVolume M Top g n f q T =
      originalHuangDisjointCutStratumVolume M Top true g n f q T +
        originalHuangDisjointCutStratumVolume M Top false g n f q T := by
  unfold originalHuangDisjointCutVolume originalHuangDisjointCutStratumVolume
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  rw [← mul_add]
  congr 1
  let K (b : Bool) (x : PositiveLengths r) : ℝ≥0∞ :=
    ∑roots:Fin 2→Fin (Top.cut o).components,
      if PairCutCover.Eligible (Top.cut o) (eulerCap (4*T)) roots ∧
          (cutAllocationLeading (Top.cut o) {roots 0,roots 1} ↔ b = true) then
        ENNReal.ofReal ((Top.cut o).volumeProduct G x.val *
          rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T *
          rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0
  let J (x : PositiveLengths r) := ∏e,ENNReal.ofReal (x.val e)
  let μ := positiveLengthMeasure.restrict (physicalBox r (2*T))
  change _ = (∫⁻x,K true x * J x ∂μ) + ∫⁻x,K false x * J x ∂μ
  have hM : Measurable (fun x => K true x * J x) :=
    (measurable_cut_stratum_density W0 Slices M N _ (Top.cut_stable o) true _ f q T B C hf hq).mul
      (Finset.measurable_prod _ (fun e _ =>
        ((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal))
  rw [← lintegral_add_left hM]
  apply lintegral_congr
  intro x
  unfold K
  rw [← add_mul, ← Finset.sum_add_distrib]
  apply congrArg (fun z : ℝ≥0∞ => z * J x)
  apply Finset.sum_congr rfl
  intro roots _
  by_cases he : PairCutCover.Eligible (Top.cut o) (eulerCap (4*T)) roots <;>
    by_cases hl : cutAllocationLeading (Top.cut o) {roots 0,roots 1} <;> simp [he,hl]

include W0 Slices N in
/-- Reordering the same physical edges preserves the intrinsic original
nonleading Huang allocation and both literal root factors. -/
theorem nonleading_orbital_physical_reindex (g m : ℕ) {n r k1 k2 : ℕ}
    (p : SlotPattern (k1+k2))
    (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) × (Fin n → Fin (Fintype.card (Vertex p)+1)))
    (e : Fin r ≃ Fin (Fintype.card p.Edge)) (x : PositiveLengths r)
    (f q : ℝ → ℝ) (T S B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q S C) :
    nonleadingAdmissibleOrbitalKernel M g m p a e x f q T S =
      nonleadingAdmissibleOrbitalKernel M g m p a (Equiv.refl _) (positiveLengthEquiv e.symm x) f q T S := by
  have heq : cutAllocationLeading ((twoRootSkeleton p e).cutData a.1 a.2)
      {selectedRoots p 0,selectedRoots p 1} ↔
      cutAllocationLeading ((twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2)
        {selectedRoots p 0,selectedRoots p 1} :=
    cutAllocationLeading_edgePullback ((twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2) e _
  unfold nonleadingAdmissibleOrbitalKernel
  rw [heq,admissible_orbital_physical_reindex W0 Slices M N g m p a e x f q T S B C hf hq]

end WP.V5.AHPairWindows
