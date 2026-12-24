import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzRealClockInterval
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualRadiusFiveSchwarzBound
import Mathlib.Topology.MetricSpace.Thickening

/-! Actual compact clock corridors give compact inverse energy domains inside radius five. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveClockDomain
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalSlowFlow PainleveGlobalPeriods PainleveGlobalUnivalence
open PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz PainleveCardano
open PainleveNote9FullDomain PainleveNativeElliptic PainleveRadiusFive
open scoped _root_.Topology

def realClockSegment (η : ℝ) : Set ℂ := Complex.ofReal '' Icc η (1 - η)

lemma realClockSegment_compact (η : ℝ) : IsCompact (realClockSegment η) :=
  isCompact_Icc.image Complex.continuous_ofReal

lemma realClockSegment_subset_image {η : ℝ} (hη : 0 < η) :
    realClockSegment η ⊆ schwarzImage := by
  rintro _ ⟨t, ht, rfl⟩
  exact actual_real_clock_mem_image ⟨hη.trans_le ht.1, by linarith [ht.2]⟩

/-- A real compact subinterval has a genuine complex corridor; the inverse lies in Omega.
The closed endpoints0,1 are never included in the interval. -/
theorem exists_real_clock_corridor {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧
      (∀ t ∈ Icc η (1 - η), ∀ w : ℂ, ‖w - (t : ℂ)‖ ≤ ε → w ∈ L) ∧
      IsCompact (schwarzInverse '' L) ∧
      (∀ w ∈ L, schwarzInverse w ∈ note9FullDomain ∧ ‖schwarzInverse w‖ < 5) := by
  let K := realClockSegment η
  have hK : IsCompact K := realClockSegment_compact η
  have hKD : K ⊆ schwarzImage := realClockSegment_subset_image hη
  obtain ⟨δ₀, hδ₀, hc⟩ := hK.exists_isCompact_cthickening
  obtain ⟨δ₁, hδ₁, hd⟩ := hK.exists_cthickening_subset_open schwarzImage_isOpen hKD
  let ε := min δ₀ (min δ₁ (1 / 5))
  have hε : 0 < ε := lt_min hδ₀ (lt_min hδ₁ (by norm_num))
  have hε₀ : ε ≤ δ₀ := min_le_left _ _
  have hε₁ : ε ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε5 : ε ≤ 1 / 5 := (min_le_right _ _).trans (min_le_right _ _)
  let L := cthickening ε K ∩ {w : ℂ | |w.im| ≤ 1 / 5}
  have hLc : IsCompact L :=
    (hc.of_isClosed_subset isClosed_cthickening (cthickening_mono hε₀ K)).inter_right
      (isClosed_le Complex.continuous_im.abs continuous_const)
  have hLD : L ⊆ schwarzImage := fun _ hw => hd (cthickening_mono hε₁ K hw.1)
  have hInv : ∀ w ∈ L, schwarzInverse w ∈ note9FullDomain ∧ ‖schwarzInverse w‖ < 5 := by
    intro w hw
    have hs := schwarzInverse_memH (hLD hw)
    have hstrip : -2 / 5 ≤ (globalOriginalSchwarz (schwarzInverse w)).im := by
      rw [schwarzInverse_right (hLD hw)]
      have hIm : |w.im| ≤ 1 / 5 := hw.2
      linarith [(abs_le.mp hIm).1]
    have hr := actual_schwarz_strip_radius hs hstrip
    exact ⟨⟨hs, by linarith⟩, hr⟩
  refine ⟨ε, hε, L, hLc, hLD, ?_, ?_, hInv⟩
  · intro t ht w hw
    refine ⟨mem_cthickening_of_dist_le w (t : ℂ) ε K ⟨t, ht, rfl⟩ ?_, ?_⟩
    · simpa only [dist_eq_norm] using hw
    · change |w.im| ≤ 1 / 5
      have hi := (Complex.abs_im_le_norm (w - (t : ℂ))).trans hw
      simpa only [sub_im, ofReal_im, sub_zero] using hi.trans hε5
  · exact hLc.image_of_continuousOn (schwarzInverse_continuousOn.mono hLD)

lemma affine_clock_uniform_error {η : ℝ} (hη : 0 < η) {t : ℝ}
    (ht : t ∈ Icc η (1 - η)) (A V : ℂ) :
    ‖A + V * (t : ℂ) - (t : ℂ)‖ ≤ ‖A‖ + ‖V - 1‖ := by
  have ht0 : 0 ≤ t := hη.le.trans ht.1
  have ht1 : t ≤ 1 := by linarith [ht.2]
  have he : A + V * (t : ℂ) - (t : ℂ) = A + (V - 1) * (t : ℂ) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) ht1)

/-- The hypotheses are ordinary coefficient limits, not an assumed desired path membership. -/
theorem actual_corridor_of_affine_limits {A V : ℕ → ℂ}
    (hA : Tendsto A atTop (𝓝 0)) (hV : Tendsto V atTop (𝓝 1))
    {η : ℝ} (hη : 0 < η) :
    ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧ IsCompact (schwarzInverse '' L) ∧
      (∀ w ∈ L, schwarzInverse w ∈ note9FullDomain ∧ ‖schwarzInverse w‖ < 5) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc η (1 - η), A n + V n * (t : ℂ) ∈ L := by
  obtain ⟨ε, hε, L, hLc, hLD, hTube, hInvCompact, hInv⟩ := exists_real_clock_corridor hη
  have he : Tendsto (fun n => ‖A n‖ + ‖V n - 1‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, add_zero] using hA.norm.add (hV.sub_const 1).norm
  refine ⟨L, hLc, hLD, hInvCompact, hInv, ?_⟩
  filter_upwards [he.eventually_le_const hε] with n hn
  intro t ht
  exact hTube t ht _ ((affine_clock_uniform_error hη ht (A n) (V n)).trans hn)


/-- Uniform positive H-distance and actual period bounds on the compact genuine inverse. -/
theorem compact_inverse_period_bounds (L : Set ℂ) (hL : IsCompact L) (hLD : L ⊆ schwarzImage) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧ ∀ w ∈ L,
      δ ≤ (schwarzInverse w).im ∧ (1 / 32 : ℝ) ≤ ‖globalOriginalJ (schwarzInverse w)‖ ∧
      ‖globalOriginalJ (schwarzInverse w)‖ ≤ H := by
  let K := schwarzInverse '' L
  have hK : IsCompact K := hL.image_of_continuousOn (schwarzInverse_continuousOn.mono hLD)
  have hKH : K ⊆ upperParameterDomain := by
    rintro _ ⟨w, hw, rfl⟩
    exact schwarzInverse_memH (hLD hw)
  obtain ⟨δ, hδ, hSep⟩ := hK.exists_forall_le' Complex.continuous_im.continuousOn
    (fun s hs => hKH hs)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (globalOriginalJ_analytic.continuousOn.mono hKH)
  refine ⟨δ, |B| + 1, hδ, by positivity, ?_⟩
  intro w hw
  have hmem : schwarzInverse w ∈ K := mem_image_of_mem _ hw
  exact ⟨hSep _ hmem, globalOriginalJ_norm_lower (hKH hmem),
    (hB _ hmem).trans (by linarith [le_abs_self B])⟩

end WP.Analysis.PainleveClockDomain
