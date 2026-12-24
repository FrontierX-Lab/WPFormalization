import Papers.WP.Proof.Local.AxisIntersection.Minimum
import Papers.WP.Proof.Local.SamplingCounting.Kernel
import Mathlib.Probability.Kernel.MeasurableLIntegral

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.WordGraphBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.AxisIntersection WP.V5.Local.SamplingCounting

/-- Number of actual deck translations whose actual minimum locus passes
through the point. This can be infinite because stabilizer translates repeat;
it is used ONLY as an existence test, never as a factorial statistic. -/
def axisTranslateCount (p : (SurfaceGroup × PSL2) × ℍ) : ℝ≥0∞ :=
  subgroupCounting p.1.1.val {g : PSL2 | g⁻¹ • p.2 ∈ axisSet p.1.2}

theorem measurable_axisTranslateCount : Measurable axisTranslateCount := by
  have hc : Continuous (fun q : ((SurfaceGroup × PSL2) × ℍ) × PSL2 =>
      (q.1.1.2,q.2⁻¹ • q.1.2)) :=
    (continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.inv).smul (continuous_snd.comp continuous_fst))
  have hrel : MeasurableSet {q : ((SurfaceGroup × PSL2) × ℍ) × PSL2 |
      q.2⁻¹ • q.1.2 ∈ axisSet q.1.1.2} :=
    (isClosed_axisSet_graph.preimage hc).measurableSet
  exact Kernel.measurable_kernel_prodMk_left
    (κ := subgroupCountingKernel.comap (fun p => p.1.1) (measurable_fst.comp measurable_fst)) hrel

/-- Literal translated minimum-locus union, quantified over the ACTUAL
subgroup. No arbitrary family enumeration or measurable selector occurs. -/
def translatedAxis (Gamma : SurfaceGroup) (w : PSL2) : Set ℍ :=
  ⋃ g : Deck Gamma, (fun z : ℍ => (g : PSL2) • z) '' axisSet w

theorem axisTranslateCount_zero_iff (p : (SurfaceGroup × PSL2) × ℍ) :
    axisTranslateCount p = 0 ↔ p.2 ∉ translatedAxis p.1.1 p.1.2 := by
  have hs : MeasurableSet {g : PSL2 | g⁻¹ • p.2 ∈ axisSet p.1.2} :=
    (isClosed_axisSet_graph.preimage
      (continuous_const.prodMk (continuous_inv.smul continuous_const))).measurableSet
  rw [axisTranslateCount,subgroupCounting,Measure.restrict_apply hs,Measure.count_eq_zero_iff]
  constructor
  · intro hempty hz
    obtain ⟨g,y,hy,he⟩ := mem_iUnion.mp hz
    have hg : (g : PSL2)⁻¹ • p.2 ∈ axisSet p.1.2 := by
      rw [←he,inv_smul_smul]
      exact hy
    have hn : (g : PSL2) ∈ ({g : PSL2 | g⁻¹ • p.2 ∈ axisSet p.1.2} ∩
        (p.1.1.val.group : Set PSL2)) := ⟨hg,g.property⟩
    rw [hempty] at hn
    exact hn
  · intro hn
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro g ⟨hg,hgG⟩
    apply hn
    exact mem_iUnion.mpr ⟨⟨g,hgG⟩,g⁻¹ • p.2,hg,smul_inv_smul g p.2⟩

/-- Joint Borel membership in the actual translated minimum-locus graph. -/
theorem measurableSet_translatedAxis :
    MeasurableSet {p : (SurfaceGroup × PSL2) × ℍ | p.2 ∈ translatedAxis p.1.1 p.1.2} := by
  have h := ((measurableSet_singleton 0).preimage measurable_axisTranslateCount).compl
  convert h using 1
  ext p
  simp only [mem_ofPred_eq,mem_compl_iff,mem_preimage,mem_singleton_iff,
    axisTranslateCount_zero_iff,not_not]

end WP.V5.Local.WordGraphBorel
