import Papers.WP.Proof.Probability.MonotoneProfile.OpenCylinders

noncomputable section
namespace WP.Probability.MonotoneProfile
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- Finite-coordinate open events control weak convergence when they locally
control the supported prelimit states. No support condition on the limit is needed. -/
theorem probabilityMeasure_tendsto_of_supported_finite_coordinates
    {E I : Type*} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (q : E → I → ℝ) (hq : ∀ t, Continuous (fun f => q f t)) (D : Set E)
    (hlocal : ∀ G : Set E, IsOpen G → ∀ f ∈ G,
      ∃ C : Set E, IsOpenCylinder q C ∧ f ∈ C ∧ C ∩ D ⊆ G)
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (hsupport : ∀ n, ∀ᵐ f ∂(μ n : Measure E), f ∈ D)
    (hfinite : ∀ (d : ℕ) (t : Fin d → I),
      Tendsto (fun n => (μ n).map (fun f i => q f (t i))) atTop
        (𝓝 (ν.map (fun f i => q f (t i))))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  let J := {C : Set E // IsOpenCylinder q C ∧ C ∩ D ⊆ G}
  let s : J → Set E := fun C => C.val
  have hs (j : J) : IsOpen (s j) := j.property.1.isOpen hq
  have hcover : G ⊆ ⋃ j, s j := by
    intro f hf
    obtain ⟨C, hC, hfC, hCG⟩ := hlocal G hG f hf
    exact mem_iUnion.mpr ⟨⟨C, hC, hCG⟩, hfC⟩
  apply le_of_forall_lt
  intro r hr
  obtain ⟨F, hF⟩ := exists_finite_open_subunion_mass_gt (ν : Measure E) s hs r
    (hr.trans_le (measure_mono hcover))
  have hC : IsOpenCylinder q (⋃ j ∈ F, s j) :=
    isOpenCylinder_finset_iUnion s F (fun j _ => j.property.1)
  obtain ⟨d, t, A, hA, heq⟩ := hC
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (hfinite d t) hA
  have hmeas : Measurable (fun f : E => fun i => q f (t i)) :=
    (continuous_pi (fun i => hq (t i))).measurable
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hmeas hA.measurableSet] at hport
  have hbound (n : ℕ) : (μ n : Measure E) ((fun f i => q f (t i)) ⁻¹' A) ≤
      (μ n : Measure E) G := by
    apply measure_mono_ae
    filter_upwards [hsupport n] with f hfD hfA
    have hfC : f ∈ ⋃ j ∈ F, s j := heq.symm ▸ hfA
    obtain ⟨j, hj, hfJ⟩ := mem_iUnion₂.mp hfC
    exact j.property.2 ⟨hfJ, hfD⟩
  rw [heq] at hF
  exact hF.trans_le (hport.trans (liminf_le_liminf (Eventually.of_forall hbound)))

end WP.Probability.MonotoneProfile
