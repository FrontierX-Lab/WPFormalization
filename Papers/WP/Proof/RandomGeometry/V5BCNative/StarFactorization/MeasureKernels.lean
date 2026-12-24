import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.QMarkLaw
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Actual Giry and s-finite infrastructure for the literal blob/star measures.
No root RN, area law or limit statement is a Source field or assumed here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

instance patchCellMeasure_sfinite (p : PatchShape) : SFinite (patchCellMeasure p) := by
  letI : SigmaFinite (angleVolume p.shape) := by
    change SigmaFinite (WP.V5.BC.angleVolume p.shape)
    infer_instance
  unfold patchCellMeasure
  infer_instance

instance rootPatchMeasure_sfinite : SFinite rootPatchMeasure := by
  unfold rootPatchMeasure
  infer_instance

instance biasedRootPatchMeasure_sfinite : SFinite biasedRootPatchMeasure := by
  unfold biasedRootPatchMeasure
  infer_instance

instance rootPatchQ_sfinite : SFinite rootPatchQ := by
  unfold rootPatchQ
  infer_instance

def rootMarkKernel : Kernel RootBlobSeed RootDecoration where
  toFun := attachRootMark
  measurable' := measurable_attachRootMark

instance rootMarkKernel_finite : IsFiniteKernel rootMarkKernel := by
  constructor
  refine ⟨1, by norm_num, ?_⟩
  intro d
  change attachRootMark d univ ≤ 1
  have hm : Measurable (fun m : PatchRootMark d.1 => (⟨d.1,(d.2,m)⟩ : RootDecoration)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  rw [attachRootMark, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    patchRootMarkMeasure_mass, uniformInterior_mass]
  split_ifs <;> norm_num

instance rootDecorationQ_sfinite : SFinite rootDecorationQ := by
  change SFinite (rootMarkKernel ∘ₘ rootPatchQ)
  infer_instance

instance sizeBiasedRootQ_sfinite : SFinite sizeBiasedRootQ := by
  unfold sizeBiasedRootQ
  infer_instance

instance ordinaryChildLaw_sfinite : SFinite ordinaryChildLaw := by
  unfold ordinaryChildLaw
  infer_instance

theorem ordinaryChildLaw_shape_mass (s : Shape) :
    ordinaryChildLaw {t | t.1 = s} =
      (ENNReal.ofReal (Fcrit (Real.pi/2)))⁻¹ *
        (ENNReal.ofReal xiCrit ^ s.numLeaves * cellMeasure (Real.pi/2) s univ) := by
  classical
  have hm := measurableSet_shape s
  have hc (r : Shape) : ((cellMeasure (Real.pi/2) r).map (Sigma.mk r)) {t | t.1 = s} =
      if r = s then cellMeasure (Real.pi/2) s univ else 0 := by
    rw [Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion r) hm]
    by_cases h : r = s
    · subst r
      simp
    · simp [h]
  rw [ordinaryChildLaw, criticalTreeMeasure, Measure.smul_apply, Measure.sum_apply _ hm]
  simp_rw [Measure.smul_apply, smul_eq_mul, hc]
  simp

/-- The actual critical child law is sigma-finite without assuming its total
mass-one theorem: distinct shapes give countably many disjoint finite cells. -/
instance ordinaryChildLaw_sigmaFinite : SigmaFinite ordinaryChildLaw := by
  have hfpos : 0 < Fcrit (Real.pi/2) := by
    rw [← legacy_F]
    exact WP.V5.BC.criticalF_pos _ (by constructor <;> linarith [Real.pi_pos])
  have hcell (s : Shape) : cellMeasure (Real.pi/2) s univ < ∞ := by
    rw [← legacy_cellMeasure]
    exact WP.V5.BC.cellMeasure_univ_lt_top _ _
  have hfinite (s : Shape) : ordinaryChildLaw {t | t.1 = s} < ∞ := by
    rw [ordinaryChildLaw_shape_mass]
    have hf : (ENNReal.ofReal (Fcrit (Real.pi/2)))⁻¹ ≠ ∞ := by
      exact ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hfpos))
    have hc := (hcell s).ne
    finiteness
  apply Measure.sigmaFinite_of_countable
    (Set.countable_range (fun s : Shape => {t : FiniteTree | t.1 = s}))
  · intro A hA
    obtain ⟨s,rfl⟩ := hA
    exact hfinite s
  · ext t
    simp only [Set.mem_sUnion, Set.mem_range, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact ⟨{u : FiniteTree | u.1 = t.1}, ⟨t.1,rfl⟩,rfl⟩

end WP.V5.Brownian.BC.StarFactor
