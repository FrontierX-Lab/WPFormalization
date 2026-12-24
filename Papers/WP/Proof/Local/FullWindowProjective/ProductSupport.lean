import Papers.WP.Proof.Local.FullWindowProjective.JointFamily
import Papers.WP.Proof.Local.FullWindowSupport.LawExtraction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
namespace WP.V5.Local.WindowProjective
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport

theorem extension_single_window (ν : ℕ → Measure (Configuration PSL2))
    (hν : ∀ n, ∀ᵐ q ∂ν n, RealizableAt n q) (μ : Measure WindowSequence)
    (hμ : IsProjectiveLimit (α := fun _ : ℕ => Configuration PSL2) μ (directedJointLaw ν)) (n : ℕ) :
    μ.map (fun W => W n)=ν n := by
  calc
    _=(μ.map ({n} : Finset ℕ).restrict).map (fun t => t ⟨n,Finset.mem_singleton_self n⟩) :=
      (Measure.map_map (measurable_pi_apply (⟨n,Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
        (Finset.measurable_restrict ({n} : Finset ℕ))).symm
    _=(directedJointLaw ν {n}).map (fun t => t ⟨n,Finset.mem_singleton_self n⟩) :=
      congrArg (fun m : Measure (({n} : Finset ℕ) → Configuration PSL2) =>
        m.map (fun t => t ⟨n,Finset.mem_singleton_self n⟩)) (hμ {n})
    _=ν n := directedJointLaw_singleton_coordinate ν n (hν n)

theorem extension_restriction_ae (ν : ℕ → Measure (Configuration PSL2)) (μ : Measure WindowSequence)
    (hμ : IsProjectiveLimit (α := fun _ : ℕ => Configuration PSL2) μ (directedJointLaw ν))
    {n m : ℕ} (hnm : n ≤ m) :
    ∀ᵐ W ∂μ, W n=restrictConfiguration (window (n : ℝ)) (W m) := by
  let I : Finset ℕ := {n,m}
  have hnI : n ∈ I := by simp [I]
  have hmI : m ∈ I := by simp [I]
  let p : (I → Configuration PSL2) → Prop := fun t =>
    t ⟨n,hnI⟩=restrictConfiguration (window (n : ℝ)) (t ⟨m,hmI⟩)
  have hp : MeasurableSet {t | p t} := measurableSet_configuration_eq
    (measurable_pi_apply _) ((measurable_restrictConfiguration _ (measurable_integer_window n)).comp
      (measurable_pi_apply _))
  have hP : ∀ᵐ t ∂directedJointLaw ν I, p t := by
    apply (ae_map_iff (measurable_finiteWindowRestriction I).aemeasurable hp).mpr
    exact Filter.Eventually.of_forall fun q => (integer_restriction_absorbs hnm q).symm
  rw [←hμ I] at hP
  exact ae_of_ae_map (Finset.measurable_restrict I).aemeasurable hP

theorem extension_coherent_support (ν : ℕ → Measure (Configuration PSL2))
    (hν : ∀ n, ∀ᵐ q ∂ν n, RealizableAt n q) (μ : Measure WindowSequence)
    (hμ : IsProjectiveLimit (α := fun _ : ℕ => Configuration PSL2) μ (directedJointLaw ν)) :
    ∀ᵐ W ∂μ, FiniteWindowRelations W := by
  have hL (n : ℕ) : ∀ᵐ W ∂μ, RealizableAt n (W n) := by
    have he : ∀ᵐ q ∂μ.map (fun W => W n), RealizableAt n q := by
      rw [extension_single_window ν hν μ hμ n]
      exact hν n
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable he
  have hR (n m : ℕ) : ∀ᵐ W ∂μ,
      n ≤ m → W n=restrictConfiguration (window (n : ℝ)) (W m) := by
    by_cases hnm : n ≤ m
    · exact (extension_restriction_ae ν μ hμ hnm).mono fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hnm h)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hR n)),ae_all_iff.mpr hL] with W hr hl
  exact (finiteWindowRelations_iff_countable_support W).mpr ⟨hr,hl⟩

theorem actual_group_law_of_product_extension (ν : ℕ → Measure (Configuration PSL2))
    (hν : ∀ n, IsProbabilityMeasure (ν n)) (hreal : ∀ n, ∀ᵐ q ∂ν n, RealizableAt n q)
    (μ : Measure WindowSequence)
    (hμ : IsProjectiveLimit (α := fun _ : ℕ => Configuration PSL2) μ (directedJointLaw ν)) :
    IsProbabilityMeasure (decodedGroupMeasure μ) ∧
      ∀ n : ℕ, (decodedGroupMeasure μ).map (fun Γ => actualFullWindow Γ n)=ν n := by
  let (I : Finset ℕ) : IsProbabilityMeasure (directedJointLaw ν I) := directedJointLaw_isProbability ν hν I
  let : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hs := extension_coherent_support ν hreal μ hμ
  refine ⟨decodedGroupMeasure_isProbability μ hs,fun n => ?_⟩
  exact (decoded_full_window_law μ hs n).trans (extension_single_window ν hreal μ hμ n)

end WP.V5.Local.WindowProjective
