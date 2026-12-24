import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalNeighbors

/-! Outside a direct shadow a single neighboring word detects every encounter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar

variable {A : SL(2, ℝ)} {x : ℝ}

private theorem compare_left (H : neighbors A x) (t s : ℝ) (ht : 0 ≤ t)
    (hs : 0 ≤ ldiff A s) (h : returns (slide A t) s) : ldiff A s < rate A := by
  have h₀ := H.left.trans (le_abs_self _)
  have h₁ : tau A ≤ tau (slide A t) := by
    simpa only [slide_zero] using (tau_slide_strict H.signs).monotone ht
  have h₂ := H.left.trans h₁
  have h₃ : |tau A| ≤ |tau (slide A t)| := by
    rw [abs_of_nonneg (by linarith [H.left] : 0 ≤ tau A)]
    exact h₁.trans (le_abs_self _)
  obtain ⟨hl, he⟩ := rate_spec (h₀.trans h₃)
  rw [abs_of_nonneg (by linarith : 0 ≤ tau (slide A t))] at he
  have hd : ldiff A s ≤ ldiff (slide A t) s := by
    rw [ldiff_slide]
    exact le_mul_of_one_le_right hs (Real.one_le_exp_iff.mpr (by linarith))
  exact hd.trans_lt (((left_iff (slide_aligned H.signs t) s (sub_nonneg.mp (hs.trans hd))
    (rate_pos _) hl he).mp h).trans_le (rate_anti h₀ h₃))

private theorem compare_right (H : neighbors A x) (t s : ℝ) (ht : t ≤ -x)
    (hs : 0 ≤ rdiff (slide A (-x)) s) (h : returns (slide A t) s) :
    rdiff (slide A (-x)) s < rate (slide A (-x)) := by
  have h₀ : 2 ≤ -tau (slide A (-x)) := by linarith [H.right]
  have h₁ : tau (slide A t) ≤ tau (slide A (-x)) := (tau_slide_strict H.signs).monotone ht
  have h₂ : |tau (slide A (-x))| ≤ |tau (slide A t)| := by
    rw [abs_of_nonpos (by linarith : tau (slide A (-x)) ≤ 0)]
    exact (neg_le_neg h₁).trans (neg_le_abs _)
  obtain ⟨hl, he⟩ := rate_spec ((h₀.trans (neg_le_abs _)).trans h₂)
  rw [abs_of_nonpos (by linarith : tau (slide A t) ≤ 0)] at he
  have hd : rdiff (slide A (-x)) s ≤ rdiff (slide A t) s := by
    rw [rdiff_slide] at hs
    rw [rdiff_slide, rdiff_slide]
    exact div_le_div_of_nonneg_left (by rw [le_div_iff₀ (Real.exp_pos _), zero_mul] at hs; exact hs)
      (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith))
  exact hd.trans_lt (((right_iff (slide_aligned H.signs t) s (sub_nonneg.mp (hs.trans hd))
    (rate_pos _) hl he).mp h).trans_le (rate_anti (h₀.trans (neg_le_abs _)) h₂))

def direct (A : SL(2, ℝ)) (s : ℝ) := ldiff A s < 0 ∧ rdiff A s < 0

def visible (A : SL(2, ℝ)) (x s : ℝ) :=
  direct A s ∨ ∃ k : ℤ, returns (slide A (k * x)) s

theorem visible_iff (H : neighbors A x) (s : ℝ) :
    visible A x s ↔ ldiff A s < rate A ∧ rdiff (slide A (-x)) s < rate (slide A (-x)) := by
  have hd : 0 ≤ rdiff (slide A (-x)) s ↔ 0 ≤ rdiff A s := by
    rw [rdiff_slide, le_div_iff₀ (Real.exp_pos _), zero_mul]
  constructor
  · rintro (⟨hl, hr⟩ | ⟨k, hk⟩)
    · exact ⟨hl.trans (rate_pos _),
        (lt_of_not_ge (mt hd.mp hr.not_ge)).trans (rate_pos _)⟩
    have h₁ := slide_aligned H.signs (k * x)
    constructor
    · rcases lt_or_ge (ldiff A s) 0 with hs|hs
      · exact hs.trans (rate_pos _)
      apply compare_left H _ s _ hs hk
      by_cases h : 0 ≤ k
      · exact mul_nonneg (by exact_mod_cast h) H.length.le
      have he : (k : ℝ) * x ≤ -x := by
        have h' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        nlinarith [H.length]
      have hl : 0 ≤ ldiff (slide A (k * x)) s := by
        rw [ldiff_slide]
        positivity
      have h' := left_return h₁ s (sub_nonneg.mp hl) hk
      exact False.elim (by linarith [(tau_slide_strict H.signs).monotone he, H.right])
    rcases lt_or_ge (rdiff (slide A (-x)) s) 0 with hs|hs
    · exact hs.trans (rate_pos _)
    apply compare_right H _ s _ hs hk
    by_cases h : k ≤ -1
    · have h' : (k : ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith [H.length]
    have he : 0 ≤ (k : ℝ) * x :=
      mul_nonneg (by exact_mod_cast (show 0 ≤ k by omega)) H.length.le
    have hr : 0 ≤ rdiff (slide A (k * x)) s := by
      rw [rdiff_slide]
      exact div_nonneg (hd.mp hs) (Real.exp_pos _).le
    have h' := right_return h₁ s (sub_nonneg.mp hr) hk
    have h'' := (tau_slide_strict H.signs).monotone he
    simp only [slide_zero] at h''
    linarith [H.left]
  rintro ⟨hl, hr⟩
  rcases le_or_gt 0 (ldiff A s) with hs|hs
  · right
    refine ⟨0, ?_⟩
    rw [Int.cast_zero, zero_mul, slide_zero]
    exact (left_iff H.signs s (sub_nonneg.mp hs) (rate_pos _) H.left_spec.1 H.left_spec.2).mpr hl
  rcases le_or_gt 0 (rdiff A s) with ht|ht
  · right
    refine ⟨-1, ?_⟩
    rw [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact (right_iff (slide_aligned H.signs _) s (sub_nonneg.mp (hd.mpr ht)) (rate_pos _)
      H.right_spec.1 H.right_spec.2).mpr hr
  exact Or.inl ⟨hs, ht⟩

end WP.Geometry.HyperbolicGaps.Normal
