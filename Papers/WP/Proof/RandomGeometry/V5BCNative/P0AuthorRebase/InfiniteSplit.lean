import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.InfiniteSector

/-! Both orientations of the original one-ended split in left/right child order. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common Common.Followup RootCone SourceTail MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.TerminalDictionary
open scoped ENNReal

theorem sector_swap (θ b : ℝ) (B : Angle → ℝ≥0∞) (hB : Measurable B) :
    (∫⁻ z in sector θ b, B z) = ∫⁻ z in sector θ b, B z.swap := by
  have h : MeasurePreserving (Prod.swap : Angle → Angle) volume volume :=
    Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)
  have he : Prod.swap ⁻¹' sector θ b = sector θ b := by
    ext z
    simp only [sector, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap,
      add_comm z.2 z.1]
    tauto
  have hr := h.restrict_preimage (sector_open θ b).measurableSet
  rw [he] at hr
  exact (congrArg (fun μ : Measure Angle => ∫⁻ z, B z ∂μ) hr.map_eq.symm).trans
    (lintegral_map hB measurable_swap)

theorem branchTest_left {A : Trajectory → ℝ≥0∞} (hA : Measurable A) (z : Angle) :
    branchTest A true z.swap =
      ∫⁻ l, ∫⁻ r, A (consTrajectory (true,z.swap,r) l) ∂finiteLaw z.2 ∂infiniteLaw z.1 := by
  have hf : SFinite (finiteLaw z.2) := by unfold finiteLaw; infer_instance
  have h : Measurable (fun p : FiniteTree × Trajectory =>
      A (consTrajectory (true,z.swap,p.1) p.2)) :=
    hA.comp (measurable_consTrajectory.comp
      ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  change (∫⁻ r, ∫⁻ l, A (consTrajectory (true,z.swap,r) l) ∂infiniteLaw z.1 ∂finiteLaw z.2) = _
  exact lintegral_lintegral_swap h.aemeasurable

theorem infinite_split {θ : ℝ} (hθ : θ ∈ Ico 0 (Real.pi / 2))
    (A : Trajectory → ℝ≥0∞) (hA : Measurable A) :
    (∫⁻ v, A v ∂infiniteLaw (Real.pi / 2)) +
      (∫⁻ z in sector θ (Real.pi / 2),
        (∫⁻ l, ∫⁻ r, A (consTrajectory (false,z,l) r) ∂infiniteLaw z.2 ∂finiteLaw z.1) +
        (∫⁻ l, ∫⁻ r, A (consTrajectory (true,z.swap,r) l) ∂finiteLaw z.2 ∂infiniteLaw z.1)) ≤
      ∫⁻ v, A v ∂infiniteLaw θ := by
  refine le_trans (le_of_eq ?_) (sector_bound hθ hA)
  congr 1
  change (∫⁻ z in sector θ (Real.pi / 2), branchTest A false z +
    (∫⁻ l, ∫⁻ r, A (consTrajectory (true,z.swap,r) l) ∂finiteLaw z.2 ∂infiniteLaw z.1)) = _
  rw [lintegral_add_left (measurable_branchTest hA false),
    lintegral_add_left (measurable_branchTest hA false),
    sector_swap _ _ _ (measurable_branchTest hA true)]
  congr 1
  exact lintegral_congr fun z => (branchTest_left hA z).symm

end WP.V5.Brownian.BC.P0AuthorRebase
