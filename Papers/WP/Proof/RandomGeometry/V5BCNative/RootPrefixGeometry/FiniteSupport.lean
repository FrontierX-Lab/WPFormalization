import Papers.WP.Proof.RandomGeometry.V5BCNative.QInfiniteRealization.Support
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.SizeMeasurable

/-! Support of the original finite forest and the exact Borel cells,
independently of marked code realizations and infinite-prefix coupling. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGeometry
open MeasureTheory Set Common VertexRoot StarFactor
open QInfiniteRealization SourceConstruction CyclicReroot
open WP.V5.Brownian.BC.Geometry

def ForestCellSupport (d : FiniteForestSeed) : Prop :=
  BlobPatchCell d.1 d.2.1.1 ∧
    ∀ j : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 j).1 (d.2.2 j).2

lemma measurableSet_forestCellSupport : MeasurableSet {d | ForestCellSupport d} := by
  apply measurableSet_setOfPred.mpr
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  have hc : Measurable (fun f : FiniteChildren p =>
      ∀ j : BlackPort p,StrictAdmissible (Real.pi/2) (f j).1 (f j).2) := by
    apply Measurable.forall
    intro j
    exact (measurableSet_finiteStrict (Real.pi/2)).mem.comp (measurable_pi_apply j)
  exact (((measurableSet_blobPatchCell p).mem.comp measurable_fst.fst).and
    (hc.comp measurable_snd))

lemma allChildren_ae_strict (p : PatchShape) :
    ∀ᵐ f : FiniteChildren p ∂Measure.pi (fun _ : BlackPort p => ordinaryChildLaw),
      ∀ j : BlackPort p,StrictAdmissible (Real.pi/2) (f j).1 (f j).2 := by
  let : IsProbabilityMeasure ordinaryChildLaw :=
    (finite_and_critical_probability (Real.pi/2) (by constructor <;> linarith [Real.pi_pos]) 1 (by omega)).2.2
  apply ae_all_iff.mpr
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : BlackPort p => ordinaryChildLaw) (i := j)).eventually
    ordinaryChildLaw_ae_strict

lemma attachOrdinary_ae_support (d : RootDecoration) (hb : BlobPatchCell d.1 d.2.1) :
    ∀ᵐ f ∂attachOrdinaryChildren d,ForestCellSupport f := by
  have hm : Measurable (fun f : FiniteChildren d.1 => (⟨d.1,(d.2,f)⟩ : FiniteForestSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion d.1).comp (measurable_const.prodMk measurable_id)
  apply (ae_map_iff hm.aemeasurable measurableSet_forestCellSupport).mpr
  exact (allChildren_ae_strict d.1).mono fun f hf => ⟨hb,hf⟩

lemma actual_finiteForestLaw_ae_support : ∀ᵐ f ∂finiteForestLaw,ForestCellSupport f := by
  unfold finiteForestLaw
  apply ae_bind_of_measurable _ _ measurable_attachOrdinaryChildren.aemeasurable _ measurableSet_forestCellSupport
  exact rootDecorationQ_ae_blobCell.mono fun d hd => attachOrdinary_ae_support d hd

lemma actual_finiteConditionedForestLaw_ae_support (n : ℕ) :
    ∀ᵐ f ∂finiteConditionedForestLaw n,ForestCellSupport f := by
  unfold finiteConditionedForestLaw
  exact Measure.ae_smul_measure (ae_restrict_of_ae actual_finiteForestLaw_ae_support) _

lemma actual_finiteConditionedForestLaw_ae_size (n : ℕ) :
    ∀ᵐ f ∂finiteConditionedForestLaw n,forestLeafCount f=n := by
  unfold finiteConditionedForestLaw
  exact Measure.ae_smul_measure (ae_restrict_mem (measurableSet_forestSize n)) _

end WP.V5.Brownian.BC.RootPrefixGeometry
