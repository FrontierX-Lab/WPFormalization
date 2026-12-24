import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalIdealGap

/-! Normal endpoints accumulating non-tangentially in a compact quotient have measure zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology

theorem frame_im (p z : ℍ) : (p.toSL2R • z).im = p.im * z.im := by
  simp only [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  simp [UpperHalfPlane.denom, Complex.normSq_apply, ← sq, Real.sq_sqrt p.im_pos.le,
    mul_comm]

def trapped (C : Set ℍ) : Set ℝ :=
  {x | ∃ z : ℕ → ℍ, (∀ n, z n ∈ C) ∧ Tendsto (fun n => (z n).re) atTop (𝓝 x) ∧
    Tendsto (fun n => (z n).im) atTop (𝓝 0) ∧
    Tendsto (fun n => (x - (z n).re) / (z n).im) atTop (𝓝 0)}

theorem side {C : Set ℍ} (A : SL(2, ℝ)) (ha : ∀ z ∈ C, 0 ≤ (A • z).re)
    (p : ℍ) {x : ℝ} (hx : x ∈ trapped C) :
    0 ≤ polynomial (A * p.toSL2R) ((x - p.re) / p.im) := by
  obtain ⟨z, hz, hr, hi, _⟩ := hx
  let F := A * p.toSL2R
  let q (n : ℕ) := p.toSL2R⁻¹ • z n
  have e (n : ℕ) : p.toSL2R • q n = z n := smul_inv_smul _ _
  have h₁ (n : ℕ) : (q n).re = ((z n).re - p.re) / p.im := by
    rw [← e n, vertical_frame_coordinate, add_sub_cancel_left, mul_div_cancel_left₀ _ p.im_pos.ne']
  have h₂ (n : ℕ) : (q n).im = (z n).im / p.im := by
    rw [← e n, frame_im, mul_div_cancel_left₀ _ p.im_pos.ne']
  have hr' : Tendsto (fun n => (q n).re) atTop (𝓝 ((x - p.re) / p.im)) :=
    ((hr.sub_const p.re).div_const p.im).congr (fun n => (h₁ n).symm)
  have hi' : Tendsto (fun n => (q n).im) atTop (𝓝 0) := by
    simpa only [zero_div] using (hi.div_const p.im).congr (fun n => (h₂ n).symm)
  have h : Tendsto (fun n => polynomial F (q n).re + F 0 0 * (q n).im * (F 1 0 * (q n).im))
      atTop (𝓝 (polynomial F ((x - p.re) / p.im))) := by
    have hc : Continuous (polynomial F) := by unfold polynomial; fun_prop
    simpa only [mul_zero, add_zero, Function.comp_apply] using ((hc.tendsto _).comp hr').add
      ((hi'.const_mul (F 0 0)).mul (hi'.const_mul (F 1 0)))
  exact ge_of_tendsto h (.of_forall fun n => test F (q n) (by
    unfold F; rw [mul_smul, e]; exact ha _ (hz n)))

theorem trapped_null (C : Set ℍ) (K : Set ℍ) (hK : IsCompact K)
    (h : ∀ z ∈ C, ∃ A : SL(2, ℝ), A • z ∈ K ∧ ∀ p ∈ C, 0 ≤ (A • p).re) :
    volume (trapped C) = 0 := by
  refine volume_zero_of_rescaled_holes _ fun x hx => ?_
  obtain ⟨z, hz, _, hy, hu⟩ := hx
  choose A ha hb using fun n => h _ (hz n)
  let B (n : ℕ) := A n * (z n).toSL2R
  have hc := (isProperMap_iff_isCompact_preimage.mp UpperHalfPlane.isProperMap_smul_I).2 hK
  have hB (n : ℕ) : B n ∈ (fun F : SL(2, ℝ) => F • UpperHalfPlane.I) ⁻¹' K := by
    change (A n * (z n).toSL2R) • UpperHalfPlane.I ∈ K
    rw [mul_smul, UpperHalfPlane.toSL2R_smul_I]
    exact ha n
  let : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  let : FirstCountableTopology SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  obtain ⟨F, _, φ, hφ, hsub⟩ := hc.tendsto_subseq hB
  obtain ⟨b, r, hr, he⟩ := interval hsub
  refine ⟨b, r / 2, fun n => (z (φ n)).im, half_pos hr, fun _ => UpperHalfPlane.im_pos _,
    hy.comp hφ.tendsto_atTop, ?_⟩
  filter_upwards [he, (hu.comp hφ.tendsto_atTop).eventually
    (Metric.ball_mem_nhds _ (half_pos hr))] with n hn ht
  intro u hu hmem
  have hs := side (A (φ n)) (hb (φ n)) (z (φ n)) hmem
  apply (hn _ ?_).not_ge hs
  simp only [mem_closedBall, Real.dist_eq] at hu ⊢
  simp only [Function.comp_apply, Real.dist_eq, sub_zero] at ht
  rw [show (x + (z (φ n)).im * u - (z (φ n)).re) / (z (φ n)).im - b =
      ((x - (z (φ n)).re) / (z (φ n)).im) + (u - b) by field_simp; ring]
  exact (abs_add_le _ _).trans (by linarith)

end WP.Geometry.HyperbolicGaps.Normal
