import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspProfileLift
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialUniform
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenContinuity

/-! Absolute convergence of the original width-one Eisenstein series from
native orbit packing and the injective physical cusp tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Function Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

private theorem cusp_point_coordinates (p : ℍ) : Cusps.upperPoint p.re ⟨p.im, p.im_pos⟩ = p := by
  apply UpperHalfPlane.ext
  exact Complex.re_add_im (p : ℂ)

private theorem cusp_strip_deck_representatives (j : Fin C.count) (z : ℍ) :
    ∃ r : CuspCosets Γ C j → Γ,
      (∀ q, leftPeripheralCoset Γ C j (r q) = q) ∧
      ∀ q, ((C.scaling j)⁻¹ • (r q : SL(2, ℝ)) • z).re ∈ Ico 0 1 := by
  let w (q : CuspCosets Γ C j) := (C.scaling j)⁻¹ • ((q.out : Γ) : SL(2, ℝ)) • z
  let m (q : CuspCosets Γ C j) : ℤ := -⌊(w q).re⌋
  let r (q : CuspCosets Γ C j) : Γ := (C.generator j)^m q * q.out
  refine ⟨r, fun q => ((leftPeripheralCoset_eq_iff Γ C j (r q) q.out).2 ⟨m q,rfl⟩).trans
    (Quotient.out_eq q), ?_⟩
  intro q
  let y : {t : ℝ // 0 < t} := ⟨(w q).im,(w q).im_pos⟩
  have hw : ((q.out : Γ) : SL(2, ℝ)) • z = C.scaling j • Cusps.upperPoint (w q).re y := by
    rw [cusp_point_coordinates]
    exact (smul_inv_smul (C.scaling j) _).symm
  have hr : (C.scaling j)⁻¹ • (r q : SL(2, ℝ)) • z = Cusps.upperPoint ((w q).re + m q) y := by
    change (C.scaling j)⁻¹ • (((C.generator j : SL(2, ℝ)) ^ m q * (q.out : SL(2, ℝ))) • z) = _
    rw [mul_smul, hw, original_cusp_generator_zpow_moves_period Γ C j, inv_smul_smul]
  rw [hr]
  have hre : (Cusps.upperPoint ((w q).re + m q) y).re = (w q).re + ↑(m q) := by
    change (((((w q).re + ↑(m q) : ℝ) : ℂ) + (y.val : ℂ) * Complex.I).re) = _
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [hre]
  rw [show (w q).re + ↑(m q) = Int.fract (w q).re by simp [m, Int.fract, sub_eq_add_neg]]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem cusp_coset_heights_bounded (j : Fin C.count) (z : ℍ) :
    ∃ M : ℝ, 0 < M ∧ ∀ q, cuspCosetHeight Γ C j q z ≤ M := by
  by_cases H : ∃ q, C.height j < cuspCosetHeight Γ C j q z
  · obtain ⟨q₀,h₀⟩ := H
    refine ⟨cuspCosetHeight Γ C j q₀ z, (C.height_pos j).trans h₀, fun q => ?_⟩
    by_cases hq : C.height j < cuspCosetHeight Γ C j q z
    · exact (congrArg (fun p => cuspCosetHeight Γ C j p z)
        (deep_cuspCosetHeight_unique Γ C j hq h₀)).le
    · exact (le_of_not_gt hq).trans h₀.le
  · push Not at H
    exact ⟨C.height j, C.height_pos j, H⟩

private theorem cusp_strip_exp_height {M : ℝ} (hM : 0 < M) (w : ℍ)
    (hx : w.re ∈ Ico (0 : ℝ) 1) (hy : w.im ≤ M) :
    w.im ≤ (M^2 + 2) * Real.exp (-dist UpperHalfPlane.I w) := by
  let d := dist UpperHalfPlane.I w
  let y := w.im
  have hp : 0 < y := w.im_pos
  have hc : Real.cosh d = (w.re^2 + y^2 + 1) / (2 * y) := by
    dsimp only [d,y]
    rw [dist_comm, UpperHalfPlane.cosh_dist']
    simp
  have he : Real.exp d ≤ 2 * Real.cosh d := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-d)]
  have hcy : 2 * Real.cosh d * y = w.re^2 + y^2 + 1 := by
    rw [hc]
    field_simp [hp.ne']
  have hxx : w.re^2 ≤ 1 := by nlinarith only [mul_le_mul hx.2.le hx.2.le hx.1 zero_le_one]
  have hyy : y^2 ≤ M^2 := by nlinarith only [mul_le_mul hy hy hp.le hM.le]
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos d)).2
  calc
    y * Real.exp d ≤ (2 * Real.cosh d) * y := by
      rw [mul_comm y]
      exact mul_le_mul_of_nonneg_right he hp.le
    _ = w.re^2 + y^2 + 1 := hcy
    _ ≤ M^2 + 2 := by linarith only [hxx,hyy]

/-- The actual original Eisenstein summands are summable at all points of
the right half-plane, without a continuation hypothesis. -/
theorem summable_original_initialEisensteinTerm
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (z : ℍ) :
    Summable (initialEisensteinTerm Γ C j s z) := by
  obtain ⟨r,hr,hStrip⟩ := cusp_strip_deck_representatives Γ C j z
  have hInj : Injective r := by
    intro q₁ q₂ he
    rw [← hr q₁,← hr q₂,he]
  obtain ⟨M,hM,hHeight⟩ := cusp_coset_heights_bounded Γ C j z
  let y (q : CuspCosets Γ C j) := ((C.scaling j)⁻¹ • (r q : SL(2, ℝ)) • z).im
  let o := C.scaling j • UpperHalfPlane.I
  let B := (M^2 + 2) * Real.exp (dist z o)
  have hB : 0 < B := by positivity
  have hY (q : CuspCosets Γ C j) : y q ≤ B * Real.exp (-dist z (r q • z)) := by
    let w : ℍ := (C.scaling j)⁻¹ • (r q : SL(2, ℝ)) • z
    have hWy : w.im ≤ M := by
      have hh := hHeight q
      rw [← hr q, cuspCosetHeight_mk] at hh
      exact hh
    have h := cusp_strip_exp_height hM w (hStrip q) hWy
    have hd : dist UpperHalfPlane.I w = dist o (r q • z) := by
      have he := (isometry_smul ℍ (C.scaling j)).dist_eq UpperHalfPlane.I w
      change dist o (C.scaling j • ((C.scaling j)⁻¹ • (r q : SL(2, ℝ)) • z)) = _ at he
      rw [smul_inv_smul] at he
      exact he.symm
    rw [hd] at h
    have ht := dist_triangle z o (r q • z)
    calc
      _ ≤ (M^2 + 2) * Real.exp (-dist o (r q • z)) := h
      _ ≤ (M^2 + 2) * Real.exp (dist z o - dist z (r q • z)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ht])) (by positivity)
      _ = _ := by rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg,mul_assoc]
  have hS := ((actual_deck_displacement_exponential_mass Γ z s.re hs).comp_injective hInj).mul_left
    (B ^ s.re)
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hS
  conv_lhs => rw [← hr q, initial_eisenstein_term_of_left_peripheral_representative]
  have hy : 0 < y q := UpperHalfPlane.im_pos _
  change ‖((y q : ℝ) : ℂ)^s‖ ≤ B ^ s.re * Real.exp (-s.re * dist z (r q • z))
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  calc
    _ ≤ (B * Real.exp (-dist z (r q • z))) ^ s.re :=
      Real.rpow_le_rpow hy.le (hY q) (zero_le_one.trans hs.le)
    _ = _ := by
      rw [Real.mul_rpow hB.le (Real.exp_pos _).le,← Real.exp_mul]
      congr 2
      ring

/-- The original right-half-plane Eisenstein wave on the actual quotient,
using the literal width-one framed-height profile. -/
def originalInitialEisenstein (j : Fin C.count) (s : ℂ) (x : ActualPDE.Surface Γ) : ℂ :=
  cuspProfile Γ C j (fun y => (y : ℂ)^s) x

/-- The initially convergent source agrees exactly with the literal original
coset sum on every representative of the actual quotient. -/
theorem original_initialEisenstein_projection (j : Fin C.count) (s : ℂ)
    (z : ℍ) : originalInitialEisenstein Γ C j s (OrbitSurface.projection Γ z) =
    ∑' q, initialEisensteinTerm Γ C j s z q := by
  rw [originalInitialEisenstein, cuspProfile_projection]
  rfl

/-- The constructed original initial profile converges locally uniformly
on actual compact balls in the original upstairs metric. -/
theorem original_initialEisenstein_tendstoUniformlyOn (j : Fin C.count) (s : ℂ)
    (hs : 1 < s.re) (z : ℍ) (R : ℝ) :
    TendstoUniformlyOn (fun (A : Finset (CuspCosets Γ C j)) w =>
      ∑ q ∈ A, initialEisensteinTerm Γ C j s w q)
      (fun w => originalInitialEisenstein Γ C j s (OrbitSurface.projection Γ w))
      Filter.atTop (Metric.closedBall z R) := by
  have hS := ((summable_original_initialEisensteinTerm Γ C j s hs z).norm).mul_left
    (Real.exp (R * s.re))
  have hB (q : CuspCosets Γ C j) (w : ℍ) (hw : w ∈ Metric.closedBall z R) :
      ‖initialEisensteinTerm Γ C j s w q‖ ≤
        Real.exp (R * s.re) * ‖initialEisensteinTerm Γ C j s z q‖ :=
    initialEisensteinTerm_dist_le Γ C j s (zero_le_one.trans hs.le) q w z R
      (Metric.mem_closedBall.mp hw)
  simpa only [original_initialEisenstein_projection] using tendstoUniformlyOn_tsum hS hB

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
