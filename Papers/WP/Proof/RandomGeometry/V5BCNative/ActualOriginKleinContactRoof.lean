import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinCompactContact

/-! Every actual contact hull carries its single exact affine roof. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Brownian.BC

private theorem affine_complex_combo (a b c : ℝ) (x y : ℂ) (d e : ℝ) (h : d + e = 1) :
    a + b * (d • x + e • y).re + c * (d • x + e • y).im =
      d * (a + b * x.re + c * x.im) + e * (a + b * y.re + c * y.im) := by
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im]
  linear_combination -a * h

/-- An actual majorant equals the intrinsic original roof at every point
of the convex hull of its true contacts. -/
theorem actual_origin_boundary_majorant_eq_envelope_on_contact_hull
    (W : ℂ → ℝ) (a b c : ℝ)
    (hMaj : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ a + b * u.re + c * u.im)
    (q : ℂ) (hq : q ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = a + b * u.re + c * u.im}) :
    a + b * q.re + c * q.im = sInf (originKleinBoundaryMajorantValues W q) := by
  let A (u : ℂ) := a + b * u.re + c * u.im
  let V := originKleinBoundaryMajorantValues W q
  have hMem : A q ∈ V := ⟨a,b,c,rfl,hMaj⟩
  have hMin : ∀ x ∈ V, A q ≤ x := by
    rintro _ ⟨d,e,f,rfl,hOther⟩
    let B (u : ℂ) := d + e * u.re + f * u.im
    have hConv : Convex ℝ {u : ℂ | A u ≤ B u} := by
      intro x hx y hy m n hm hn hmn
      change A (m • x + n • y) ≤ B (m • x + n • y)
      rw [show A (m • x + n • y) = m * A x + n * A y from
        affine_complex_combo a b c x y m n hmn]
      rw [show B (m • x + n • y) = m * B x + n * B y from
        affine_complex_combo d e f x y m n hmn]
      exact add_le_add (mul_le_mul_of_nonneg_left hx hm) (mul_le_mul_of_nonneg_left hy hn)
    exact convexHull_min (fun u hu => hu.2.symm.le.trans (hOther u hu.1)) hConv hq
  exact (le_csInf ⟨_,hMem⟩ hMin).antisymm (csInf_le ⟨_,hMin⟩ hMem)

set_option maxHeartbeats 1250000 in
-- The equality face of two original affine majorants is convex along every contact chord.
/-- Two true faces of the same original envelope meet exactly in the
convex hull of their original common contact vertices. -/
theorem actual_origin_boundary_contact_hulls_inter (W : ℂ → ℝ)
    (a b c d e f : ℝ)
    (hA : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ a + b * u.re + c * u.im)
    (hB : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ d + e * u.re + f * u.im) :
    let A (u : ℂ) := a + b * u.re + c * u.im
    let B (u : ℂ) := d + e * u.re + f * u.im
    let C := {u : ℂ | ‖u‖ = 1 ∧ W u = A u}
    let D := {u : ℂ | ‖u‖ = 1 ∧ W u = B u}
    convexHull ℝ C ∩ convexHull ℝ D = convexHull ℝ (C ∩ D) := by
  intro A B C D
  let T : Set ℂ := {u | A u ≤ B u ∧ (A u = B u → u ∈ convexHull ℝ (C ∩ D))}
  have hCT : C ⊆ T := by
    rintro u ⟨hu,he⟩
    refine ⟨he.symm.le.trans (hB _ hu),?_⟩
    intro hEq
    exact subset_convexHull ℝ (C ∩ D) ⟨⟨hu,he⟩,⟨hu,he.trans hEq⟩⟩
  have hConv : Convex ℝ T := by
    intro x hx y hy m n hm hn hmn
    have hAffA : A (m • x + n • y) = m * A x + n * A y :=
      affine_complex_combo a b c x y m n hmn
    have hAffB : B (m • x + n • y) = m * B x + n * B y :=
      affine_complex_combo d e f x y m n hmn
    change A (m • x + n • y) ≤ B (m • x + n • y) ∧
      (A (m • x + n • y) = B (m • x + n • y) → m • x + n • y ∈ convexHull ℝ (C ∩ D))
    rw [hAffA,hAffB]
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left hx.1 hm)
      (mul_le_mul_of_nonneg_left hy.1 hn),?_⟩
    intro hEq
    rcases hm.eq_or_lt with rfl | hm
    · have hN : n = 1 := by simpa only [zero_add] using hmn
      have hY : A y = B y := by simpa only [hN,zero_mul,zero_add,one_mul] using hEq
      simpa only [hN,zero_smul,one_smul,zero_add] using hy.2 hY
    rcases hn.eq_or_lt with rfl | hn
    · have hM : m = 1 := by simpa only [add_zero] using hmn
      have hX : A x = B x := by simpa only [hM,zero_mul,add_zero,one_mul] using hEq
      simpa only [hM,zero_smul,one_smul,add_zero] using hx.2 hX
    have hX : A x = B x := hx.1.antisymm (le_of_not_gt fun h =>
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hm)
        (mul_le_mul_of_nonneg_left hy.1 hn.le)).ne hEq)
    have hY : A y = B y := hy.1.antisymm (le_of_not_gt fun h =>
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.1 hm.le)
        (mul_lt_mul_of_pos_left h hn)).ne hEq)
    exact convex_convexHull ℝ _ (hx.2 hX) (hy.2 hY) hm.le hn.le hmn
  apply Subset.antisymm
  · rintro q ⟨hqC,hqD⟩
    have hEq : A q = B q :=
      (actual_origin_boundary_majorant_eq_envelope_on_contact_hull W a b c hA q hqC).trans
        (actual_origin_boundary_majorant_eq_envelope_on_contact_hull W d e f hB q hqD).symm
    exact (convexHull_min hCT hConv hqC).2 hEq
  · intro q hq
    exact ⟨convexHull_mono inter_subset_left hq,convexHull_mono inter_subset_right hq⟩

end WP.V5.Brownian.BC
