import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorRecipe
import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.ActualTreeProbabilities

/-! The uniform choice of a black port and independent inputs form a measurable law. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common P0RootProposal MeasureTheory Set VertexRoot
open scoped ENNReal

theorem measurable_attachAt_section (S : ClassicalSpineSource FixedCutProduct.halfType)
    (p : PatchShape) (I : BlackPort p) :
    Measurable (fun x : Coordinates p.shape => attachAt S ⟨p,x⟩ I) := by
  let _ : IsProbabilityMeasure (criticalTreeMeasure (Real.pi / 2)) :=
    CriticalNormalization.actual_criticalTreeMeasure_probability _ FixedCutProduct.halfType.property
  let Z := (OtherBlackPort p I → FiniteTree) × Spine FixedCutProduct.halfType.val
  let ν : Measure Z :=
    (Measure.pi (fun _ : OtherBlackPort p I => criticalTreeMeasure (Real.pi / 2))).prod
      S.probability
  have hm : Measurable (fun q : Coordinates p.shape × Z =>
      (⟨p,q.1,I,q.2⟩ : RootInfiniteSeed)) :=
    (WP.V5.BC.measurable_sigma_inclusion p).comp
      (measurable_fst.prodMk ((WP.V5.BC.measurable_sigma_inclusion I).comp measurable_snd))
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have h (x : Coordinates p.shape) :
      attachAt S ⟨p,x⟩ I A = ν (Prod.mk x ⁻¹'
        ((fun q : Coordinates p.shape × Z => (⟨p,q.1,I,q.2⟩ : RootInfiniteSeed)) ⁻¹' A)) :=
    Measure.map_apply (hm.comp measurable_prodMk_left) hA
  simp_rw [h]
  exact measurable_measure_prodMk_left (hm hA)

theorem attach_apply (S : ClassicalSpineSource FixedCutProduct.halfType)
    (d : RootBlobSeed) {A : Set RootInfiniteSeed} (hA : MeasurableSet A) :
    attach S d A = (blackPorts d.1 : ℝ≥0∞)⁻¹ * ∑ I, attachAt S d I A := by
  have hm : Measurable (attachAt S d) := measurable_of_countable _
  rw [attach, Measure.bind_apply hA hm.aemeasurable, P0RootProposal.uniformBlackPort,
    lintegral_smul_measure,
    lintegral_count, tsum_fintype]
  rfl

theorem measurable_attach (S : ClassicalSpineSource FixedCutProduct.halfType) :
    Measurable (attach S) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Function.comp_apply, attach_apply S _ hA]
  apply measurable_const.mul
  exact Finset.measurable_fun_sum (Finset.univ : Finset (BlackPort p)) (fun i _ =>
    (Measure.measurable_coe hA).comp (measurable_attachAt_section S p i))

end WP.V5.Brownian.BC.P0AuthorRebase
