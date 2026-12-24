import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSquareSmoothCutoffBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Compact smooth localizers in the original physical affine charts. -/

noncomputable section
set_option autoImplicit false
open Set Metric Complex
open scoped ContDiff

namespace WP.V5.Spectral.SchulzeExact

private lemma affine_chart_re (c : ℂ) (δ : ℝ) (u : ℝ × ℝ) :
    (affinePhysicalSquare c δ u).re = c.re + δ * u.1 := by
  simp [affinePhysicalSquare]

private lemma affine_chart_im (c : ℂ) (δ : ℝ) (u : ℝ × ℝ) :
    (affinePhysicalSquare c δ u).im = c.im + δ * u.2 := by
  simp [affinePhysicalSquare]

/-- The open chart is the interior of the same affine period cell. -/
theorem isOpen_actual_open_physical_square (c : ℂ) (δ : ℝ) (hδ : 0 < δ) :
    IsOpen (affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1)) := by
  let U : Set ℂ := re ⁻¹' Ioo c.re (c.re + δ) ∩ im ⁻¹' Ioo c.im (c.im + δ)
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_Ioo.preimage continuous_im)
  convert hU using 1
  ext z
  constructor
  · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
    change (affinePhysicalSquare c δ (x,y)).re ∈ Ioo c.re (c.re + δ) ∧
      (affinePhysicalSquare c δ (x,y)).im ∈ Ioo c.im (c.im + δ)
    rw [affine_chart_re,affine_chart_im]
    exact ⟨⟨by nlinarith [hx.1],by nlinarith [hx.2]⟩,
      ⟨by nlinarith [hy.1],by nlinarith [hy.2]⟩⟩
  · rintro ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
    let x := (z.re - c.re) / δ
    let y := (z.im - c.im) / δ
    have hx : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hx₁) hδ,(div_lt_iff₀ hδ).mpr (by linarith)⟩
    have hy : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hy₁) hδ,(div_lt_iff₀ hδ).mpr (by linarith)⟩
    refine ⟨(x,y),⟨hx,hy⟩,Complex.ext ?_ ?_⟩
    · rw [affine_chart_re]
      dsimp [x]
      field_simp [hδ.ne']
      ring
    · rw [affine_chart_im]
      dsimp [y]
      field_simp [hδ.ne']
      ring

/-- A neighborhood of a physical point contains a complete closed
period cell with a real smooth localizer equal to one at the point. -/
theorem exists_actual_physical_chart_bump (z : ℂ) (V : Set ℂ) (hV : IsOpen V)
    (hz : z ∈ V) :
    ∃ (c : ℂ) (δ : ℝ) (η : ℂ → ℝ), 0 < δ ∧
      affinePhysicalSquare c δ '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ V ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ η z = 1 ∧
      (∀ w, 0 ≤ η w ∧ η w ≤ 1) ∧
      tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hV z hz
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  let c : ℂ := ⟨z.re - δ/2,z.im - δ/2⟩
  let b : ContDiffBump z := ⟨δ/8,δ/4,by positivity,by linarith⟩
  refine ⟨c,δ,b,hδ,?_,b.contDiff,b.hasCompactSupport,b.one_of_mem_closedBall
    (mem_closedBall_self (by positivity)),fun w => ⟨b.nonneg,b.le_one⟩,?_⟩
  · apply Subset.trans _ hBall
    rintro w ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    have he : affinePhysicalSquare c δ (x,y) - z =
        ((δ * (x - 1/2) : ℝ) : ℂ) + ((δ * (y - 1/2) : ℝ) : ℂ) * I := by
      apply Complex.ext
      · rw [Complex.sub_re,affine_chart_re]
        simp [c, Complex.mul_re]
        ring
      · rw [Complex.sub_im,affine_chart_im]
        simp [c, Complex.mul_im]
        ring
    have hx' : |x - 1/2| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hy' : |y - 1/2| ≤ (1 / 2 : ℝ) := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    rw [Metric.mem_ball,dist_eq_norm,he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hδ]
    have hBound := add_le_add (mul_le_mul_of_nonneg_left hx' hδ.le)
      (mul_le_mul_of_nonneg_left hy' hδ.le)
    refine hBound.trans_lt ?_
    dsimp [δ]
    linarith
  · rw [b.tsupport_eq]
    intro w hw
    rw [Metric.mem_closedBall,dist_eq_norm] at hw
    have hRe : |w.re - z.re| ≤ δ / 4 := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hw
    have hIm : |w.im - z.im| ≤ δ / 4 := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans hw
    let x := (w.re - c.re) / δ
    let y := (w.im - c.im) / δ
    have hx : x ∈ Ioo (0 : ℝ) 1 := by
      have h := abs_le.mp hRe
      exact ⟨div_pos (by dsimp [c]; linarith) hδ,
        (div_lt_iff₀ hδ).mpr (by dsimp [c]; linarith)⟩
    have hy : y ∈ Ioo (0 : ℝ) 1 := by
      have h := abs_le.mp hIm
      exact ⟨div_pos (by dsimp [c]; linarith) hδ,
        (div_lt_iff₀ hδ).mpr (by dsimp [c]; linarith)⟩
    refine ⟨(x,y),⟨hx,hy⟩,Complex.ext ?_ ?_⟩
    · rw [affine_chart_re]
      dsimp [x]
      field_simp [hδ.ne']
      ring
    · rw [affine_chart_im]
      dsimp [y]
      field_simp [hδ.ne']
      ring

end WP.V5.Spectral.SchulzeExact
