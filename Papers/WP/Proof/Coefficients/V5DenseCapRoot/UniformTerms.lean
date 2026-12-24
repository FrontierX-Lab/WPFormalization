import Papers.WP.Proof.Coefficients.V5DenseCapRoot.CauchyIdentification

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails
open scoped Topology BigOperators

theorem cap_root_terms_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ g in atTop, ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L0) → ∀ j : ℕ,
        ‖weightedCapRootTerm P G b p L g (n g) a0 c j‖ ≤ D*powerTail (-3/2) j := by
  obtain ⟨C,hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  obtain ⟨K,hK,hroot⟩ := root_term_uniform_bound P n hn a0 c hc
  refine ⟨C*K,mul_pos hC hK,?_⟩
  filter_upwards [hroot,eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hrg hg hng
  intro L hL j
  have hx := general_planar_saddle_mem g (n g) hg hng
  have hb := hcap L hL (primitiveSaddleX g (n g)) ⟨hx.1.le,hx.2.le⟩ j
  have hr := hrg j
  have hnn : 0 ≤ weightedCapRootTerm P G b p L g (n g) a0 c j :=
    mul_nonneg hb.1 hr.1
  rw [Real.norm_eq_abs,abs_of_nonneg hnn]
  calc
    _ ≤ (C*powerTail (-3/2) j)*K := mul_le_mul hb.2 hr.2 hr.1 (hb.1.trans hb.2)
    _ = _ := by ring

/-- Pointwise-in-degree convergence remains true with arbitrarily varying
actual boundary lengths in the full fixed box. No limit for the lengths is needed. -/
theorem varying_cap_root_term_difference (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (hLs : ∀ g i t, Ls g i t ∈ Icc (0 : ℝ) L0)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2) (j : ℕ) :
    Tendsto (fun g => weightedCapRootTerm P G b p (Ls g) g (n g) a0 c j -
      PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j) atTop (𝓝 0) := by
  obtain ⟨C,_hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  have hx := (dense_saddle_tendsto_left n hn).mono_right nhdsWithin_le_nhds
  have hδ := ((hx.pow j).mul (root_term_tendsto_one P n hn a0 c j hc)).sub_const (xCritical^j)
  simp only [mul_one,sub_self] at hδ
  have hδn := hδ.norm
  simp only [norm_zero] at hδn
  have hupper := hδn.const_mul (C*powerTail (-3/2) j/xCritical^j)
  simp only [mul_zero] at hupper
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hupper
  intro g
  have hb := hcap (Ls g) (hLs g) xCritical ⟨Analysis.xCritical_pos_parameter.le,le_refl _⟩ j
  have hxp : 0 < xCritical^j := pow_pos Analysis.xCritical_pos_parameter j
  have hcoeff : 0 ≤ PowerSeries.coeff j (capProductSeries P G b p (Ls g)) :=
    nonneg_of_mul_nonneg_left hb.1 hxp
  have hcoef_bound : ‖PowerSeries.coeff j (capProductSeries P G b p (Ls g))‖ ≤
      C*powerTail (-3/2) j/xCritical^j := by
    rw [Real.norm_eq_abs,abs_of_nonneg hcoeff]
    exact (le_div_iff₀ hxp).mpr hb.2
  have he : weightedCapRootTerm P G b p (Ls g) g (n g) a0 c j -
      PowerSeries.coeff j (capProductSeries P G b p (Ls g))*xCritical^j =
      PowerSeries.coeff j (capProductSeries P G b p (Ls g))*
        (primitiveSaddleX g (n g)^j*rootCoefficientTerm P g (n g) a0 c j-xCritical^j) := by
    unfold weightedCapRootTerm
    ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_right hcoef_bound (norm_nonneg _)

end WP.V5.Stage1.CapRoot
