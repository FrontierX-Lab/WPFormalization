import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralCompactRetainedLifts
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionWaistDisplacement

/-! Exact physical displacement cutoffs imply all four bounds needed
for the common compact representative of the retained surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.SchulzeReflection WP.V5.Spectral.FunnelPingPongProof

private theorem twice_sinh_sq_le_displacement (e d : ℝ) (he : 0 < e) (hd : 2*e ≤ d) :
    (2*Real.sinh e)^2 ≤ 2*(Real.cosh d-1) := by
  have hC : Real.cosh (2*e) ≤ Real.cosh d := Real.cosh_le_cosh.mpr (by
    rw [abs_of_pos (by positivity : 0 < 2*e),abs_of_nonneg (by linarith : 0 ≤ d)]
    exact hd)
  nlinarith only [hC,Real.cosh_two_mul e,Real.cosh_sq_sub_sinh_sq e]

private theorem normalized_period_translate_same_original_point (s : ℝ≥0) (z : ℍ) :
    OrbitSurface.projection (sourceGroup s) ((scaling (s : ℝ))⁻¹ • (parabolicA 2 • z)) =
      OrbitSurface.projection (sourceGroup s) ((scaling (s : ℝ))⁻¹ • z) := by
  have h : parabolicA (rho (s : ℝ)) ∈ sourceGroup s := by
    change parabolicA (rho (s : ℝ)) ∈ twoParabolicSLGroup (rho (s : ℝ))
    exact Subgroup.subset_closure (by simp [twoParabolicSLGroup])
  let g : sourceGroup s := ⟨parabolicA (rho (s : ℝ)),h⟩
  let P := scaling (s : ℝ)
  have hMove : P⁻¹ • (parabolicA 2 • z) = g • (P⁻¹ • z) := by
    change P⁻¹ • (parabolicA 2 • z) = (parabolicA (rho (s : ℝ))) • (P⁻¹ • z)
    rw [← mul_smul,← scaling_conjugate_A s,show P⁻¹*(P*parabolicA (rho (s : ℝ))*P⁻¹)=
      parabolicA (rho (s : ℝ))*P⁻¹ by group,mul_smul]
  rw [hMove,OrbitSurface.projection_smul]

/-- On each compact waist interval, retaining points outside the actual
three displacement plateaus and the actual third open disk gives a
uniform compact set of original lifts. -/
theorem exists_literal_retained_lifts_of_actual_displacement (S : Set ℝ≥0)
    (hS : IsCompact S) (hS₀ : S.Nonempty)
    (retained : (s : ℝ≥0) → Set (OrbitSurface (sourceGroup s)))
    (e e₀ : ℝ) (he : 0 < e) (he₀ : 0 < e₀)
    (hPlateau : ∀ s ∈ S, ∀ z : ℍ,
      OrbitSurface.projection (sourceGroup s) ((scaling (s : ℝ))⁻¹ • z) ∈ retained s →
      2*e ≤ dist z (parabolicA 2 • z) ∧
      2*e ≤ dist z (parabolicB (lowerParameter (s : ℝ)) • z) ∧
      2*e₀ ≤ dist z ((parabolicA 2 * parabolicB (lowerParameter (s : ℝ))) • z) ∧
      1-2*radius (s : ℝ) ≤ (z.re-1)^2+z.im^2) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ s ∈ S,
      retained s ⊆ OrbitSurface.projection (sourceGroup s) '' K := by
  let w (s : ℝ≥0) := lowerParameter (s : ℝ)
  have hw : Continuous w := by
    unfold w lowerParameter rho
    fun_prop
  obtain ⟨s₀,hs₀,hMax⟩ := hS.exists_isMaxOn hS₀ hw.continuousOn
  let Y := (Real.sinh e)⁻¹
  let Q := w s₀/(2*Real.sinh e)
  let A := 2*Real.sinh e₀
  have hE : 0 < Real.sinh e := Real.sinh_pos_iff.mpr he
  have hA : 0 < A := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he₀)
  refine exists_literal_compact_retained_lifts S hS hS₀ retained Y Q A (inv_pos.mpr hE)
    (div_pos (lowerParameter_pos s₀) (by positivity)) hA ?_
  intro s hs z hz
  obtain ⟨hFirst,hSecond,_,_⟩ := hPlateau s hs z hz
  have hFirst' : 2*Real.sinh e ≤ 2/z.im := by
    have hE' : 2*(Real.cosh (dist z (parabolicA 2 • z))-1) = (2/z.im)^2 := by
      rw [parabolicA_cosh_displacement]
      field_simp [z.im_ne_zero]
      <;> ring
    have h' := twice_sinh_sq_le_displacement e _ he hFirst
    rw [hE'] at h'
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp h'
  have hHeight : z.im ≤ Y := by
    dsimp only [Y]
    rw [← one_div]
    apply (le_div_iff₀ hE).mpr
    have hMul := (le_div_iff₀ z.im_pos).mp hFirst'
    nlinarith only [hMul]
  have hSecond' : z.im ≤ Q*(z.re^2+z.im^2) := by
    have h := twice_sinh_sq_le_displacement e _ he hSecond
    rw [parabolicB_cosh_displacement] at h
    have hw₀ : 0 ≤ w s := (lowerParameter_pos s).le
    have h' := (sq_le_sq₀ (by positivity : 0 ≤ 2*Real.sinh e)
      (by positivity : 0 ≤ w s*‖(z : ℂ)‖^2/z.im)).mp h
    have h'' := (le_div_iff₀ z.im_pos).mp h'
    rw [Complex.sq_norm,Complex.normSq_apply,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im] at h''
    calc
      _ ≤ (w s/(2*Real.sinh e))*(z.re^2+z.im^2) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (by positivity : 0 < 2*Real.sinh e)).mpr
        simpa only [mul_comm z.im,pow_two] using h''
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hMax hs) (by positivity))
        (by positivity)
  let z' : ℍ := if 0 ≤ z.re then z else parabolicA 2 • z
  have hz' : OrbitSurface.projection (sourceGroup s) ((scaling (s : ℝ))⁻¹ • z') ∈ retained s := by
    by_cases h : 0 ≤ z.re
    · simpa only [z',ite_eq_left h] using hz
    · simpa only [z',ite_eq_right h,normalized_period_translate_same_original_point] using hz
  obtain ⟨_,_,hThird,hCore⟩ := hPlateau s hs z' hz'
  let y := positiveReflectionRepresentative z
  have hyR : y.re = |z.re| := rfl
  have hyI : y.im = z.im := rfl
  have hAux : z'.im = y.im ∧ (z'.re-1)^2 = (y.re-1)^2 ∧
      (z'.re-1)*z'.im = (y.re-1)*y.im ∨
      z'.im = y.im ∧ (z'.re-1)^2 = (y.re-1)^2 ∧
      (z'.re-1)*z'.im = -((y.re-1)*y.im) := by
    by_cases h : 0 ≤ z.re
    · left
      simp [z',h,hyR,hyI,abs_of_nonneg h]
    · right
      have hXY := parabolicA_coe_smul 2 z
      have hX := congrArg Complex.re hXY
      have hI := congrArg Complex.im hXY
      simp only [Complex.add_re,Complex.ofReal_re,UpperHalfPlane.coe_re] at hX
      simp only [Complex.add_im,Complex.ofReal_im,UpperHalfPlane.coe_im,add_zero] at hI
      change (parabolicA 2 • z).re = z.re+2 at hX
      rw [show z' = parabolicA 2 • z by simp only [z',ite_eq_right h],hyR,hyI,hX,hI,
        abs_of_nonpos (not_le.mp h).le]
      exact ⟨rfl,by ring,by ring⟩
  obtain ⟨hY,hR⟩ : z'.im = y.im ∧ (z'.re-1)^2 = (y.re-1)^2 := hAux.elim
    (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
  let c := 1-2*radius (s : ℝ)
  have hSq (x : ℍ) : ‖((x : ℂ)-1)^2 - (c : ℂ)‖^2 =
      ((x.re-1)^2-x.im^2-c)^2 + (2*((x.re-1)*x.im))^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [pow_two,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,
      UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,sub_zero]
    ring
  have hNorm : ‖((z' : ℂ)-1)^2 - ((1-2*radius (s : ℝ) : ℝ) : ℂ)‖ =
      ‖((y : ℂ)-1)^2 - ((1-2*radius (s : ℝ) : ℝ) : ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖((z' : ℂ)-1)^2 - (c : ℂ)‖^2 = ‖((y : ℂ)-1)^2 - (c : ℂ)‖^2
    rw [hSq,hSq,hR]
    rcases hAux with h | h
    · rw [h.2.2,hY]
    · rw [h.2.2,hY]
      ring
  have hRadius := radius_pos (s : ℝ)
  have hThird' : A ≤ ‖((y : ℂ)-1)^2 - ((1-2*radius (s : ℝ) : ℝ) : ℂ)‖ /
      (radius (s : ℝ)*z.im) := by
    have h := twice_sinh_sq_le_displacement e₀ _ he₀ hThird
    rw [reflection_waist_cosh_displacement,hNorm,hY] at h
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp h
  refine ⟨hHeight,hSecond',?_,hThird'⟩
  rw [hY,hR] at hCore
  change 1-2*radius (s : ℝ) ≤ (|z.re|-1)^2+z.im^2 at hCore
  convert hCore using 2 <;> ring

end WP.V5.Spectral.SchulzeExact
