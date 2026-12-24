import Papers.WP.Proof.HigherOrder.V5GaussianExtractedConvolution

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology ENNReal

def gaussianRestrictOrdinaryDomain (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (V : Set ℂ) (hV : IsOpen V) (hconv : Convex ℝ V)
    (hcover : ∀ Y ∈ gaussianParameterSegment ν, (Y:ℂ) ∈ V) (hsub : V ⊆ D.domain) :
    GaussianOrdinaryData p Ω U S Bc Yc ν := {
  D with
    domain := V
    domain_open := hV
    domain_convex := hconv
    domain_subset := fun _Y hY => D.domain_subset (hsub hY)
    covers_segment := hcover
    variance_analytic := D.variance_analytic.mono hsub
    mean_analytic := D.mean_analytic.mono hsub
    density_analytic := D.density_analytic.mono hsub
    q_analytic := D.q_analytic.mono (prod_mono hsub Subset.rfl)
    phase_analytic := D.phase_analytic.mono (prod_mono hsub Subset.rfl)
    ratio_analytic := D.ratio_analytic.mono (prod_mono hsub Subset.rfl)
    inverse_analytic := D.inverse_analytic.mono (prod_mono hsub Subset.rfl)
    normalizer_analytic := D.normalizer_analytic.mono (prod_mono hsub Subset.rfl)
    axis_normalization := fun Y hY => D.axis_normalization Y (hsub hY)
    fold_equation := fun Y hY => D.fold_equation Y (hsub hY)
    inverse_equations := fun Y hY => D.inverse_equations Y (hsub hY) }

lemma gaussian_density_bounded_subdomain (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      (∀ Y ∈ gaussianParameterSegment ν, (Y:ℂ) ∈ V) ∧ V ⊆ D.domain ∧
      ∃ M : ℝ, 0 < M ∧ ∀ Y ∈ V, ‖D.invDensity Y‖ ≤ M := by
  let a : ℝ := densityY ν
  let K : Set ℂ := Complex.ofReal '' Icc a y₀
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hKD : K ⊆ D.domain := by rintro z ⟨Y,hY,rfl⟩;exact D.covers_segment Y hY
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (D.density_analytic.continuousOn.mono hKD)
  let M : ℝ := max C 0+1
  have hM : 0 < M := by dsimp only [M];linarith only [le_max_right C 0]
  have hCM : C < M := by dsimp only [M];linarith only [le_max_left C 0]
  let O : Set ℂ := interior {z | z ∈ D.domain ∧ ‖D.invDensity z‖ < M}
  have hO : IsOpen O := isOpen_interior
  have hcoverO (Y : ℝ) (hY : Y ∈ Icc a y₀) : (Y:ℂ) ∈ O := by
    have hYD := D.covers_segment Y hY
    have hnorm : ‖D.invDensity Y‖ < M := (hC Y ⟨Y,hY,rfl⟩).trans_lt hCM
    have hn : ∀ᶠ z : ℂ in 𝓝 (Y:ℂ), ‖D.invDensity z‖ < M :=
      (D.density_analytic Y hYD).continuousAt.norm.tendsto.eventually (eventually_lt_nhds hnorm)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [D.domain_open.mem_nhds hYD,hn] with z hz hm
    exact ⟨hz,hm⟩
  obtain ⟨V,hV,hconv,hcoverV,hVO⟩ := gaussian_convex_segment_neighborhood a y₀ O hO hcoverO
  have hprop (Y : ℂ) (hY : Y ∈ V) : Y ∈ D.domain ∧ ‖D.invDensity Y‖ < M :=
    (interior_subset : interior {z | z ∈ D.domain ∧ ‖D.invDensity z‖ < M} ⊆
      {z | z ∈ D.domain ∧ ‖D.invDensity z‖ < M}) (hVO hY)
  exact ⟨V,hV,hconv,hcoverV,(fun Y hY => (hprop Y hY).1),M,hM,fun Y hY => (hprop Y hY).2.le⟩

lemma gaussian_restrict_raw_norm_le (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν)
    (V : Set ℂ) (hV : IsOpen V) (hconv : Convex ℝ V)
    (hcover : ∀ Y ∈ gaussianParameterSegment ν, (Y:ℂ) ∈ V) (hsub : V ⊆ D.domain)
    (L : ℕ → ℂ → ℂ) (s : ℕ) :
    rawGaussianAmplitudeNorm L (gaussianRestrictOrdinaryDomain p Ω U S Bc Yc ν D V hV hconv hcover hsub) s ≤
      rawGaussianAmplitudeNorm L D s := by
  refine iSup_le (fun Y => iSup_le (fun hY => iSup_le (fun w => iSup_le (fun hw => ?_))))
  exact gaussian_transformed_norm_le_raw p Ω U S Bc Yc ν D L s Y (hsub hY) w hw

end WP.HigherOrder.V5
