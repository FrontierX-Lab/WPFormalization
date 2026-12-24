import Papers.WP.Proof.External.PainleveAnalyticDefinitions
import Mathlib

/-! Convex neighborhoods of genuine straight paths in the original CCH slit.
These geometry lemmas make no analytic continuation claim. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric
open WP.External.PainleveAnalytic

lemma borelSlit_open : IsOpen borelSlit := by
  exact (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_lt Complex.continuous_re.abs continuous_const)

lemma zero_mem_borelSlit : (0:ℂ) ∈ borelSlit := by
  simp [borelSlit]

lemma borelSlit_smul {p : ℂ} (hp : p ∈ borelSlit) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : t • p ∈ borelSlit := by
  by_cases ht0 : t=0
  · subst t; simpa using zero_mem_borelSlit
  rcases hp with hp | hp
  · left
    simpa only [Complex.smul_im, smul_eq_mul] using mul_ne_zero ht0 hp
  · right
    rw [Complex.smul_re, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hp

lemma segment_subset_borelSlit {p : ℂ} (hp : p∈borelSlit) :
    segment ℝ (0:ℂ) p ⊆ borelSlit := by
  rw [segment_eq_image]
  rintro z ⟨t, ht, rfl⟩
  simpa using borelSlit_smul hp ht

lemma exists_compact_convex_path_neighborhood {p : ℂ} (hp : p∈borelSlit) :
    ∃ K : Set ℂ, IsCompact K ∧ Convex ℝ K ∧ (0:ℂ)∈interior K ∧
      p∈interior K ∧ K⊆borelSlit := by
  have hseg : IsCompact (segment ℝ (0:ℂ) p) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ,hδ,hsub⟩ := hseg.exists_cthickening_subset_open borelSlit_open
    (segment_subset_borelSlit hp)
  refine ⟨cthickening δ (segment ℝ (0:ℂ) p), hseg.cthickening,
    (convex_segment (0:ℂ) p).cthickening δ, ?_, ?_, hsub⟩
  · exact thickening_subset_interior_cthickening _ _
      (self_subset_thickening hδ _ (left_mem_segment ℝ _ _))
  · exact thickening_subset_interior_cthickening _ _
      (self_subset_thickening hδ _ (right_mem_segment ℝ _ _))

lemma slit_denominator_ne_zero {p : ℂ} (hp : p∈borelSlit) : p^2-1≠0 := by
  intro he
  have hsq : p^2=1 := sub_eq_zero.mp he
  rcases (sq_eq_one_iff).mp hsq with hp1 | hpn1
  · subst p; simp [borelSlit] at hp
  · subst p; simp [borelSlit] at hp

lemma compact_slit_inverse_bound {K : Set ℂ} (hK : IsCompact K) (hsub : K⊆borelSlit) :
    ∃ M : ℝ, 0<M ∧ ∀ p∈K, ‖(p^2-1)⁻¹‖≤M := by
  have hc : ContinuousOn (fun p : ℂ => (p^2-1)⁻¹) K :=
    ((continuous_id.pow 2).sub continuous_const).continuousOn.inv₀
      (fun p hp => slit_denominator_ne_zero (hsub hp))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max M 1, lt_of_lt_of_le (by norm_num) (le_max_right _ _), ?_⟩
  intro p hp
  exact (hM p hp).trans (le_max_left _ _)

end WP.Analysis.PainleveBorel
