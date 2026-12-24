import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiTest

/-! The two Wirtinger derivatives agree in L² norm by integration by parts. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

private def prod : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp conjCLE.toContinuousLinearMap

private theorem integrable_prod {u v : ℂ → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hc : HasCompactSupport u) : Integrable (fun x => prod (u x) (v x)) := by
  have h := hc.comp_left (g := conjCLE) (map_zero conjCLE)
  exact ((conjCLE.continuous.comp hu).mul hv).integrable_of_hasCompactSupport h.mul_right

private theorem partial_inner (u : Test) (a b : ℂ) :
    ⟪partialL a u, partialL b u⟫_ℂ =
      -∫ z, prod (u.val z) (fderiv ℝ (D b u) z a) := by
  have he : ⟪partialL a u, partialL b u⟫_ℂ =
      ∫ z, prod (D a u z) (D b u z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [partial_ae a u, partial_ae b u] with z ha hb
    rw [ha, hb, RCLike.inner_apply']
    rfl
  let v : Test := ⟨D b u, smooth_D _ _, compact_D _ _⟩
  have hi := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := prod) (f := u.val) (g := v.val) (v := a) (μ := volume)
    (integrable_prod (smooth_D a u).continuous (smooth v).continuous (compact_D a u))
    (integrable_prod (smooth u).continuous (smooth_D a v).continuous (compact u))
    (integrable_prod (smooth u).continuous (smooth v).continuous (compact u))
    (fun z _ => (smooth u).differentiable (by simp) z)
    (fun z _ => (smooth v).differentiable (by simp) z)
  rw [he]
  exact (neg_eq_iff_eq_neg.mp hi.symm)

private theorem mixed_D (u : Test) (a b z : ℂ) :
    fderiv ℝ (D b u) z a = fderiv ℝ (fderiv ℝ u.val) z a b := by
  let L := ContinuousLinearMap.apply ℝ ℂ b
  have h := (smooth u).fderiv_right (m := ∞) (by simp)
  change fderiv ℝ (L ∘ fderiv ℝ u.val) z a = _
  rw [fderiv_comp _ L.differentiableAt (h.differentiable (by simp) z),
    ContinuousLinearMap.fderiv]
  rfl

theorem mixed_inner (u : Test) (a b : ℂ) :
    ⟪partialL a u, partialL b u⟫_ℂ = ⟪partialL b u, partialL a u⟫_ℂ := by
  rw [partial_inner, partial_inner]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [mixed_D, mixed_D, (smooth u).contDiffAt.isSymmSndFDerivAt (by simp) a b]

theorem energy (u : Test) : ‖hol u‖ = ‖anti u‖ := by
  have hi : ⟪hol u, hol u⟫_ℂ = ⟪anti u, anti u⟫_ℂ := by
    change ⟪partialL 1 u - I • partialL I u, partialL 1 u - I • partialL I u⟫_ℂ =
      ⟪partialL 1 u + I • partialL I u, partialL 1 u + I • partialL I u⟫_ℂ
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_I, mixed_inner u I 1]
    ring
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp (by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hi])

end WP.Analysis.PlanarRegularity.Beltrami
