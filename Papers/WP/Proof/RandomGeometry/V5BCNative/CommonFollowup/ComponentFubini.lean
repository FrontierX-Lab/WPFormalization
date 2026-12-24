import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ComponentKernels

/-! One actual oriented root cell, disintegrated into its split angles and
side/continuation component kernels. No normalizing probability hypothesis. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

def branchDensity (s : Shape) (c : WP.V5.BC.PrefixContext Unit)
    (ab : ℝ × ℝ) (xy : WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.plug .nil)) : ℝ≥0∞ :=
  sideDensity ab.1 s xy.1 * WP.V5.BC.infinitePrefixDensity ab.2 c xy.2

theorem measurable_branchDensity (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    Measurable (Function.uncurry (branchDensity s c)) :=
  ((measurable_sideDensity s).comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
    ((measurable_infinitePrefixDensity_joint c).comp
      (measurable_fst.snd.prodMk measurable_snd.snd))

def branchBaseMeasure (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    Measure (WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.plug .nil)) :=
  (WP.V5.BC.angleVolume s).prod (WP.V5.BC.angleVolume (c.plug .nil))

instance branchBaseMeasure_sfinite (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    SFinite (branchBaseMeasure s c) := by
  unfold branchBaseMeasure
  infer_instance

def branchDensityKernel (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :=
  (Kernel.const (ℝ × ℝ) (branchBaseMeasure s c)).withDensity (branchDensity s c)

instance branchDensityKernel_sfinite (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    IsSFiniteKernel (branchDensityKernel s c) := by
  unfold branchDensityKernel
  apply Kernel.IsSFiniteKernel.withDensity
  intro ab xy
  apply ENNReal.mul_ne_top
  · unfold sideDensity
    split_ifs <;> simp
  · unfold WP.V5.BC.infinitePrefixDensity
    split_ifs <;> simp

theorem branchCoordinatesKernel_eq_density (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    branchCoordinatesKernel s c = branchDensityKernel s c := by
  apply Kernel.ext
  intro ab
  rw [branchCoordinatesKernel_apply, ← sideCellKernel_apply s ab.1,
    ← prefixComponentKernel_apply c ab.2]
  rw [sideCellKernel, prefixComponentKernel,
    Kernel.withDensity_apply _ (measurable_sideDensity s),
    Kernel.withDensity_apply _ (measurable_infinitePrefixDensity_joint c),
    Kernel.const_apply, Kernel.const_apply]
  have hside : Measurable (fun x : WP.V5.BC.Coordinates s => sideDensity ab.1 s x) :=
    (measurable_sideDensity s).comp (measurable_const.prodMk measurable_id)
  have htail : Measurable (fun x : WP.V5.BC.Coordinates (c.plug .nil) =>
      WP.V5.BC.infinitePrefixDensity ab.2 c x) :=
    (measurable_infinitePrefixDensity_joint c).comp (measurable_const.prodMk measurable_id)
  rw [prod_withDensity hside htail]
  rw [branchDensityKernel, Kernel.withDensity_apply _ (measurable_branchDensity s c),
    Kernel.const_apply]
  rfl

def branchIntegratedMeasure (θ : ℝ) (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :=
  splitAngleMeasure θ ⊗ₘ branchCoordinatesKernel s c

theorem measurable_splitDensity (θ : ℝ) :
    Measurable (fun ab : ℝ × ℝ => ENNReal.ofReal (orientedSplitDensity θ ab.1 ab.2)) := by
  have hs : Measurable (fun ab : ℝ × ℝ => ab.1 + ab.2) := measurable_fst.add measurable_snd
  have hdom : MeasurableSet {ab : ℝ × ℝ |
      0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ θ < ab.1 + ab.2 ∧ ab.1 + ab.2 < Real.pi} :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_const hs).inter (measurableSet_lt hs measurable_const)))
  unfold orientedSplitDensity
  exact (Measurable.ite hdom
    (((measurable_Fcrit.comp measurable_fst).mul (measurable_H.comp measurable_snd)).div_const _)
    measurable_const).ennreal_ofReal

/-- The fixed-base density of the actual conditional-angle composition product. -/
theorem branchIntegrated_density (θ : ℝ) (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    branchIntegratedMeasure θ s c =
      ((volume : Measure (ℝ × ℝ)).prod (branchBaseMeasure s c)).withDensity
        (fun q => ENNReal.ofReal (orientedSplitDensity θ q.1.1 q.1.2) *
          branchDensity s c q.1 q.2) := by
  rw [branchIntegratedMeasure, branchCoordinatesKernel_eq_density]
  change (volume.withDensity (fun ab : ℝ × ℝ =>
      ENNReal.ofReal (orientedSplitDensity θ ab.1 ab.2))) ⊗ₘ
      (Kernel.const (ℝ × ℝ) (branchBaseMeasure s c)).withDensity (branchDensity s c) = _
  letI : IsSFiniteKernel ((Kernel.const (ℝ × ℝ) (branchBaseMeasure s c)).withDensity
      (branchDensity s c)) := branchDensityKernel_sfinite s c
  rw [Measure.withDensity_compProd_withDensity (measurable_splitDensity θ)
    (measurable_branchDensity s c), Measure.compProd_const]

/-- The weighted measure transport through the actual measurable coordinate
permutation; a short measure calculation used only for these BC cells. -/
theorem map_withDensity_equiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (e : A ≃ᵐ B) (μ : Measure A) (ν : Measure B) (hm : μ.map e = ν)
    (f : A → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (f ∘ e.symm) := by
  rw [← hm, WP.V5.BC.withDensity_map_pullback _ _ e.measurable _
    (hf.comp e.symm.measurable)]
  congr 1
  congr 1
  funext x
  simp only [Function.comp_apply, e.symm_apply_apply]

open Classical in
theorem sideDensity_mul (a : ℝ) (s : Shape) (x : WP.V5.BC.Coordinates s) (z : ℝ≥0∞) :
    sideDensity a s x * z = sideCellWeight a s *
      (if WP.V5.BC.Admissible a s x then z else 0) := by
  rw [sideDensity_eq_indicator]
  by_cases hx : WP.V5.BC.Admissible a s x
  · rw [Set.indicator_of_mem (show x ∈ {x | WP.V5.BC.Admissible a s x} from hx), ite_eq_left hx]
  · rw [Set.indicator_of_notMem (show x ∉ {x | WP.V5.BC.Admissible a s x} from hx),
      ite_eq_right hx, zero_mul, mul_zero]

/-- One complete right-spine context component is the actual generative
split-angle/side-cell/remaining-prefix measure after its literal root split. -/
theorem right_component_disintegration (θ : SpineType) (s : Shape)
    (c : WP.V5.BC.PrefixContext Unit) :
    (WP.V5.BC.infinitePrefixComponent θ.val (.right () s c)).map
      (WP.V5.BC.splitBranch s (c.plug .nil)) = branchIntegratedMeasure θ.val s c := by
  let f : WP.V5.BC.Coordinates (.node () s (c.plug .nil)) → ℝ≥0∞ :=
    fun x => WP.V5.BC.infinitePrefixDensity θ.val (.right () s c) x
  have hf : Measurable f := WP.V5.BC.measurable_infinitePrefixDensity θ.val (.right () s c)
  change ((WP.V5.BC.angleVolume (.node () s (c.plug .nil))).withDensity f).map
    (WP.V5.BC.splitBranch s (c.plug .nil)) = _
  rw [map_withDensity_equiv (WP.V5.BC.splitBranch s (c.plug .nil)) _ _
    (WP.V5.BC.measurePreserving_splitBranch s (c.plug .nil)).map_eq f hf]
  rw [branchIntegrated_density]
  apply congrArg (fun f => ((volume : Measure (ℝ × ℝ)).prod
    (branchBaseMeasure s c)).withDensity f)
  funext q
  have hp := right_prefix_density θ s c ((WP.V5.BC.splitBranch s (c.plug .nil)).symm q)
  erw [(WP.V5.BC.splitBranch s (c.plug .nil)).apply_symm_apply] at hp
  rw [branchDensity, sideDensity_mul]
  change f ((WP.V5.BC.splitBranch s (c.plug .nil)).symm q) = _
  simpa only [mul_assoc] using hp

end WP.V5.Brownian.BC.Common.Followup
