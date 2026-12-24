import Papers.WP.Proof.Spectral.CriticalMatching.Trials.EuclideanGreen

/-! Local Green symmetry for a compact test supported in an actual chart.
The other function requires regularity only on that chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private def directionalDerivative (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z a

private theorem partial_contDiffOn {U : Set ℂ} (hU : IsOpen U) (a : ℂ)
    {f : ℂ → ℂ} {m n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f U) (hn : m+1 ≤ n) :
    ContDiffOn ℝ m (directionalDerivative a f) U := by
  intro z hz
  have hDf := (ContDiffWithinAt.contDiffAt (hf z hz) (hU.mem_nhds hz)).fderiv_right hn
  exact (hDf.clm_apply contDiffAt_const).contDiffWithinAt

private theorem laplacian_eq_partial_sum {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian f z = directionalDerivative 1 (directionalDerivative 1 f) z + directionalDerivative Complex.I (directionalDerivative Complex.I f) z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have hD (v : ℂ) : directionalDerivative v (directionalDerivative v f) z = iteratedFDeriv ℝ 2 f z ![v,v] := by
    let A : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
    have hFd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h := A.hasFDerivAt.comp z hFd.hasFDerivAt
    change fderiv ℝ (A ∘ fderiv ℝ f) z v = _
    rw [h.fderiv,ContinuousLinearMap.comp_apply,iteratedFDeriv_two_apply]
    rfl
  rw [hD,hD]

/-- A locally continuous factor times a globally continuous compact
factor supported in that same chart is integrable. -/
theorem integrable_mul_compact_in_chart {U : Set ℂ} {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    Integrable (fun z => f z * g z) := by
  have hK : IsCompact (tsupport g) := hc
  have hOn : IntegrableOn (fun z => f z * g z) (tsupport g) volume :=
    ((hf.mono hs).mul hg.continuousOn).integrableOn_compact hK
  have h : (tsupport g).indicator (fun z => f z * g z) = fun z => f z * g z := by
    funext z
    by_cases hz : z ∈ tsupport g
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz,mul_zero]
  have hI : Integrable ((tsupport g).indicator (fun z : ℂ => f z * g z)) :=
    (integrable_indicator_iff (isClosed_tsupport g).measurableSet).mpr hOn
  rwa [h] at hI

private theorem local_second_direction_symmetry {U : Set ℂ} (hU : IsOpen U)
    (f φ : ℂ → ℂ) (hf : ContDiffOn ℝ 2 f U) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφC : HasCompactSupport φ) (hφS : tsupport φ ⊆ U) (a : ℂ) :
    (∫ z, f z * directionalDerivative a (directionalDerivative a φ) z) =
      ∫ z, directionalDerivative a (directionalDerivative a f) z * φ z := by
  have hf₁ : ContDiffOn ℝ 1 (directionalDerivative a f) U := partial_contDiffOn hU a hf (by norm_num)
  have hf₂ : ContinuousOn (directionalDerivative a (directionalDerivative a f)) U :=
    (partial_contDiffOn hU a hf₁ (m := 0) (by norm_num)).continuousOn
  have hφ₁ : ContDiff ℝ (⊤ : ℕ∞) (directionalDerivative a φ) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hφ₂ : Continuous (directionalDerivative a (directionalDerivative a φ)) :=
    ((hφ₁.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hφ₁C := hφC.fderiv_apply ℝ a
  have hφ₂C := hφ₁C.fderiv_apply ℝ a
  have hφ₁S : tsupport (directionalDerivative a φ) ⊆ U := (tsupport_fderiv_apply_subset ℝ a).trans hφS
  have hφ₂S : tsupport (directionalDerivative a (directionalDerivative a φ)) ⊆ U := (tsupport_fderiv_apply_subset ℝ a).trans hφ₁S
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := a)
    (integrable_mul_compact_in_chart hf₁.continuousOn hφ₁.continuous hφ₁C hφ₁S)
    (integrable_mul_compact_in_chart hf.continuousOn hφ₂ hφ₂C hφ₂S)
    (integrable_mul_compact_in_chart hf.continuousOn hφ₁.continuous hφ₁C hφ₁S)
    (fun z hz => ((hf z (hφ₁S hz)).contDiffAt (hU.mem_nhds (hφ₁S hz))).differentiableAt two_ne_zero)
    (fun z _ => hφ₁.differentiable (by simp) z)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := a)
    (integrable_mul_compact_in_chart hf₂ hφ.continuous hφC hφS)
    (integrable_mul_compact_in_chart hf₁.continuousOn hφ₁.continuous hφ₁C hφ₁S)
    (integrable_mul_compact_in_chart hf₁.continuousOn hφ.continuous hφC hφS)
    (fun z hz => ((hf₁ z (hφS hz)).contDiffAt (hU.mem_nhds (hφS hz))).differentiableAt one_ne_zero)
    (fun z _ => hφ.differentiable (by simp) z)
  change (∫ z, f z*directionalDerivative a (directionalDerivative a φ) z) = -(∫ z, directionalDerivative a f z*directionalDerivative a φ z) at h1
  change (∫ z, directionalDerivative a f z*directionalDerivative a φ z) = -(∫ z, directionalDerivative a (directionalDerivative a f) z*φ z) at h2
  rw [h1,h2,neg_neg]

/-- Green symmetry on any open complex chart with a single compact smooth
test and an arbitrary twice continuously differentiable local function. -/
theorem local_euclidean_green_symmetry {U : Set ℂ} (hU : IsOpen U)
    (f φ : ℂ → ℂ) (hf : ContDiffOn ℝ 2 f U) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφC : HasCompactSupport φ) (hφS : tsupport φ ⊆ U) :
    (∫ z, f z * (-Laplacian.laplacian φ z)) =
      ∫ z, (-Laplacian.laplacian f z) * φ z := by
  have hLapφ (z : ℂ) := laplacian_eq_partial_sum ((hφ.of_le (by simp)).contDiffAt (x := z))
  have hLapF (z : ℂ) :
      Laplacian.laplacian f z * φ z =
        (directionalDerivative 1 (directionalDerivative 1 f) z + directionalDerivative Complex.I (directionalDerivative Complex.I f) z)*φ z := by
    by_cases hz : z ∈ U
    · rw [laplacian_eq_partial_sum ((hf z hz).contDiffAt (hU.mem_nhds hz))]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hφS h)),mul_zero,mul_zero]
  have hL (a : ℂ) : Integrable (fun z => f z*directionalDerivative a (directionalDerivative a φ) z) := by
    have hφ₁ : ContDiff ℝ (⊤ : ℕ∞) (directionalDerivative a φ) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    refine integrable_mul_compact_in_chart hf.continuousOn
      (((hφ₁.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous)
      ((hφC.fderiv_apply ℝ a).fderiv_apply ℝ a) ?_
    exact (tsupport_fderiv_apply_subset ℝ a).trans ((tsupport_fderiv_apply_subset ℝ a).trans hφS)
  have hR (a : ℂ) : Integrable (fun z => directionalDerivative a (directionalDerivative a f) z*φ z) := by
    have hf₁ : ContDiffOn ℝ 1 (directionalDerivative a f) U := partial_contDiffOn hU a hf (by norm_num)
    exact integrable_mul_compact_in_chart
      (partial_contDiffOn hU a hf₁ (m := 0) (by norm_num)).continuousOn hφ.continuous hφC hφS
  simp_rw [hLapφ,mul_neg,mul_add,neg_mul,hLapF,add_mul]
  rw [integral_neg,integral_neg,integral_add (hL 1) (hL Complex.I),integral_add (hR 1) (hR Complex.I),
    local_second_direction_symmetry hU f φ hf hφ hφC hφS 1,
    local_second_direction_symmetry hU f φ hf hφ hφC hφS Complex.I]

#print axioms local_euclidean_green_symmetry

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
