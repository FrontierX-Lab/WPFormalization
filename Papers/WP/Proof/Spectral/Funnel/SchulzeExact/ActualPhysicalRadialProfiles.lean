import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff

/-! In the genuine signed or reciprocal-height area coordinate the
original exterior cutoffs have compact differentiated transitions. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem support_deriv_of_plateaus (f : ℝ → ℝ) (A B : ℝ)
    (hA : ∀ x ≤ A, f x = 1) (hB : ∀ x ≥ B, f x = 0) :
    tsupport (deriv f) ⊆ Icc A B := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hn
  rcases lt_or_ge x A with h | h
  · have hEq : f =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact hA y hy.le
    exact hx (hEq.deriv_eq.trans (deriv_const x 1))
  · have h' : B < x := lt_of_not_ge fun h' => hn ⟨h,h'⟩
    have hEq : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact hB y hy.le
    exact hx (hEq.deriv_eq.trans (deriv_const x 0))

/-- The original marked physical cutoff is smooth with its literal
compact first-derivative band in the same signed area variable. -/
theorem actual_signed_area_cutoff_profile (A B : ℝ) (hBA : B < A) :
    let f (a : ℝ) := physicalEndExteriorCutoff (-A) (-B) (-a)
    ContDiff ℝ ∞ f ∧ (∀ a ≤ B, f a = 1) ∧ (∀ a ≥ A, f a = 0) ∧
      tsupport (deriv f) ⊆ Icc B A ∧ HasCompactSupport (deriv f) := by
  intro f
  have hC : ContDiff ℝ ∞ f := (physical_end_cutoffs_contDiff (-A) (-B)).1.comp contDiff_id.neg
  have hL (a : ℝ) (ha : a ≤ B) : f a = 1 :=
    (physical_end_cutoffs_right (neg_lt_neg hBA) (neg_le_neg ha)).1
  have hR (a : ℝ) (ha : A ≤ a) : f a = 0 :=
    (physical_end_cutoffs_left (neg_lt_neg hBA) (neg_le_neg ha)).1
  have hBand := support_deriv_of_plateaus f B A hL hR
  exact ⟨hC,hL,hR,hBand,isCompact_Icc.of_isClosed_subset (isClosed_tsupport (deriv f)) hBand⟩

/-- The ordinary cusp height cutoff is extended by its actual plateau
through the unused nonpositive reciprocal area cell. -/
def reciprocalHeightExteriorCutoff (l u a : ℝ) : ℝ :=
  if 0 < a then physicalEndExteriorCutoff l u a⁻¹ else 1

/-- The genuine width-one cusp derivative is supported on the exact
compact reciprocal-height transition, with the literal exterior plateau. -/
theorem actual_reciprocal_height_cutoff_profile (l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    let f := reciprocalHeightExteriorCutoff l u
    ContDiff ℝ ∞ f ∧ (∀ a ≤ u⁻¹, f a = 1) ∧ (∀ a ≥ l⁻¹, f a = 0) ∧
      tsupport (deriv f) ⊆ Icc u⁻¹ l⁻¹ ∧ HasCompactSupport (deriv f) := by
  intro f
  have hu : 0 < u := hl.trans hlu
  have hL (a : ℝ) (ha : a ≤ u⁻¹) : f a = 1 := by
    change (if 0 < a then physicalEndExteriorCutoff l u a⁻¹ else 1) = 1
    by_cases h : 0 < a
    · rw [if_pos h]
      exact (physical_end_cutoffs_right hlu ((le_inv_comm₀ hu h).mpr ha)).1
    · exact if_neg h
  have hR (a : ℝ) (ha : l⁻¹ ≤ a) : f a = 0 := by
    have h : 0 < a := (inv_pos.mpr hl).trans_le ha
    change (if 0 < a then physicalEndExteriorCutoff l u a⁻¹ else 1) = 0
    rw [if_pos h]
    exact (physical_end_cutoffs_left hlu ((inv_le_comm₀ h hl).mpr ha)).1
  have hC : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro a
    by_cases ha : 0 < a
    · have hEq : f =ᶠ[𝓝 a] fun x => physicalEndExteriorCutoff l u x⁻¹ := by
        filter_upwards [Ioi_mem_nhds ha] with x hx
        exact if_pos (show 0 < x from hx)
      exact ((physical_end_cutoffs_contDiff l u).1.contDiffAt.comp a
        (contDiffAt_id.inv ha.ne')).congr_of_eventuallyEq hEq
    · have h : a < u⁻¹ := (le_of_not_gt ha).trans_lt (inv_pos.mpr hu)
      have hEq : f =ᶠ[𝓝 a] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with x hx
        exact hL x hx.le
      exact contDiffAt_const.congr_of_eventuallyEq hEq
  have hBand := support_deriv_of_plateaus f u⁻¹ l⁻¹ hL hR
  exact ⟨hC,hL,hR,hBand,isCompact_Icc.of_isClosed_subset (isClosed_tsupport (deriv f)) hBand⟩

end WP.V5.Spectral.SchulzeExact
