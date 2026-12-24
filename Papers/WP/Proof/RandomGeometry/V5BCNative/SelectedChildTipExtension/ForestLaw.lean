import Papers.WP.Proof.RandomGeometry.V5BCNative.SelectedChildTipExtension.MarkKernel

/-! Literal auxiliary-tip extension of the SAME whole finite forest law.
Whole forest marginal and actual selected-child identity are preserved. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedChildTipExtension
open Common VertexRoot StarFactor SelectedChildJoint ResidualChildPrefixKernel
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory

def forestTipKernel (n : ℕ) : Kernel FiniteForestSeed MarkedCemetery :=
  recordedTipKernel.comap (jointCode n) (measurable_jointCode n)

instance forestTipKernel_markov (n : ℕ) : IsMarkovKernel (forestTipKernel n) := by
  unfold forestTipKernel
  infer_instance

def retainedForestTipKernel (n : ℕ) : Kernel FiniteForestSeed (FiniteForestSeed × MarkedCemetery) :=
  Kernel.id ×ₖ forestTipKernel n

instance retainedForestTipKernel_markov (n : ℕ) : IsMarkovKernel (retainedForestTipKernel n) := by
  unfold retainedForestTipKernel
  infer_instance

def tipForestLaw (n : ℕ) : Measure (FiniteForestSeed × MarkedCemetery) :=
  retainedForestTipKernel n ∘ₘ finiteConditionedForestLaw n

lemma retainedForestTipKernel_eq_map (n : ℕ) (d : FiniteForestSeed) :
    retainedForestTipKernel n d=(forestTipKernel n d).map (Prod.mk d) := by
  ext A hA
  rw [retainedForestTipKernel,Kernel.id_prod_apply' _ d hA,
    Measure.map_apply (f := Prod.mk d) (measurable_const.prodMk measurable_id) hA]

/-- Exact raw whole-forest marginal, including every child and all marks. -/
theorem actual_tipForestLaw_first (n : ℕ) :
    (tipForestLaw n).map Prod.fst=finiteConditionedForestLaw n := by
  rw [tipForestLaw,Measure.map_comp _ _ measurable_fst,←Kernel.fst_eq,
    retainedForestTipKernel,Kernel.fst_prod,Measure.id_comp]

/-- The original actually selected child is kept; only its auxiliary tip
is new. This is an a.e. identity on the full original forest extension. -/
theorem actual_tipForestLaw_selected_child (n : ℕ) :
    ∀ᵐ p ∂tipForestLaw n, unmarkedTag p.2=selectedChildTag (jointCode n p.1) := by
  have hP : MeasurableSet {p : FiniteForestSeed × MarkedCemetery |
      unmarkedTag p.2=selectedChildTag (jointCode n p.1)} :=
    measurableSet_eq_fun (measurable_unmarkedTag.comp measurable_snd)
      (measurable_selectedChildTag.comp ((measurable_jointCode n).comp measurable_fst))
  apply Measure.ae_comp_of_ae_ae hP
  apply Eventually.of_forall
  intro d
  rw [retainedForestTipKernel_eq_map]
  apply (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable hP).mpr
  exact actual_recordedTipKernel_fibre (jointCode n d)

end WP.V5.Brownian.BC.SelectedChildTipExtension
