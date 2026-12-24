import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonSectorFibres

/-! Exact transverse line readouts at the literal angular joins of the
original dart rails, including their common radial seam. -/

noncomputable section
set_option autoImplicit false

open Set WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors

namespace WP.V5.Stage1.GeodesicNeighborhood

private theorem cross_unitRay_sub (a b : ℝ) : cross (unitRay a) (unitRay b) = Real.sin (b-a) := by
  unfold unitRay
  rw [Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I]
  simp only [cross,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,
    zero_add,add_zero,Real.sin_sub]
  ring

/-- Positive vertex half-corners whose sector is within a single
semicircle avoid the line containing that semicircle's boundary rays. -/
theorem ribbon_halfCorner_cross_pos_of_sector_in_semicircle {n : ℕ}
    (a : Fin n → ℝ) (i : Fin n) (θ : ℝ)
    (h₁ : a i < cyclicSectorEnd a i) (h₂ : cyclicSectorEnd a i < a i + 2 * Real.pi)
    (hStart : θ ≤ a i) (hEnd : cyclicSectorEnd a i ≤ θ + Real.pi)
    (side : Bool) (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r) :
    0 < cross (unitRay θ) (ribbonHalfCorner a i side s r) := by
  obtain ⟨t,ht,v,hv,he⟩ := ribbonHalfCorner_phase a i h₁ h₂ side hs hr
  rw [he,cross_smul_right,cross_unitRay_sub]
  exact mul_pos hv (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (hStart.trans_lt ht.1))
    (by linarith only [ht.2,hEnd]))

private theorem ribbon_halfCorner_cross (q : ℂ) {n : ℕ} (a : Fin n → ℝ)
    (i : Fin n) (side : Bool) (s r : ℝ) :
    cross q (ribbonHalfCorner a i side s r) =
      s * cross q (unitRay (if side then cyclicSectorEnd a i else a i)) +
        r * cross q (unitRay ((a i + cyclicSectorEnd a i)/2)) := by
  have hAdd (x y : ℂ) : cross q (x+y) = cross q x + cross q y := by
    simp only [cross,Complex.add_re,Complex.add_im]
    ring
  rw [ribbonHalfCorner,hAdd,cross_smul_right,cross_smul_right]

/-- If the two outgoing rays of one original angular join straddle a
line through the vertex, its positive-level joined collar meets the line
at most once, counting the shared seam only once. -/
theorem ribbon_joined_halfCorners_transverse_line_subsingleton {n : ℕ}
    (a : Fin n → ℝ) (i : Fin n) (q : ℂ) (r : ℝ)
    (hFirst : 0 < cross q (unitRay (a i)))
    (hSecond : cross q (unitRay (cyclicSectorEnd a i)) < 0) :
    (((fun s => ribbonHalfCorner a i false s r) '' Ici 0) ∪
      ((fun s => ribbonHalfCorner a i true s r) '' Ici 0)) ∩ {z | cross q z = 0}
      |>.Subsingleton := by
  let c₀ := cross q (unitRay (a i))
  let c₁ := cross q (unitRay (cyclicSectorEnd a i))
  let m := r * cross q (unitRay ((a i + cyclicSectorEnd a i)/2))
  have hZero₀ (s : ℝ) (h : cross q (ribbonHalfCorner a i false s r) = 0) :
      s*c₀+m = 0 := by simpa only [ribbon_halfCorner_cross, Bool.false_eq_true, ite_false] using h
  have hZero₁ (s : ℝ) (h : cross q (ribbonHalfCorner a i true s r) = 0) :
      s*c₁+m = 0 := by simpa only [ribbon_halfCorner_cross,ite_true] using h
  have hMixed (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h₀ : u*c₀+m = 0) (h₁ : v*c₁+m = 0) :
      u = 0 ∧ v = 0 := by
    have hEq : u*c₀ = v*c₁ := by linarith only [h₀,h₁]
    have hPos : 0 ≤ u*c₀ := mul_nonneg hu hFirst.le
    have hNeg : v*c₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv hSecond.le
    have hU : u*c₀ = 0 := by linarith only [hEq,hPos,hNeg]
    have hV : v*c₁ = 0 := hEq.symm.trans hU
    exact ⟨(mul_eq_zero.mp hU).resolve_right hFirst.ne', (mul_eq_zero.mp hV).resolve_right hSecond.ne⟩
  have hSeam : ribbonHalfCorner a i false 0 r = ribbonHalfCorner a i true 0 r := by
    simp only [ribbonHalfCorner,zero_smul,zero_add]
  intro x hx y hy
  obtain ⟨hX,hcX⟩ := hx
  obtain ⟨hY,hcY⟩ := hy
  rcases hX with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;> rcases hY with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · have e : u*c₀ = v*c₀ := by linarith only [hZero₀ u hcX,hZero₀ v hcY]
    exact congrArg (fun s => ribbonHalfCorner a i false s r) (mul_right_cancel₀ hFirst.ne' e)
  · obtain ⟨rfl,rfl⟩ := hMixed u v hu hv (hZero₀ u hcX) (hZero₁ v hcY)
    exact hSeam
  · obtain ⟨rfl,rfl⟩ := hMixed v u hv hu (hZero₀ v hcY) (hZero₁ u hcX)
    exact hSeam.symm
  · have e : u*c₁ = v*c₁ := by linarith only [hZero₁ u hcX,hZero₁ v hcY]
    exact congrArg (fun s => ribbonHalfCorner a i true s r) (mul_right_cancel₀ hSecond.ne e)

end WP.V5.Stage1.GeodesicNeighborhood
