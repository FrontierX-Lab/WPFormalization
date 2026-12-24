import Papers.WP.Proof.Geometry.TwoIdealTriangleArea
import Papers.WP.Proof.Geometry.KleinHomeomorph
import Papers.WP.Proof.Geometry.VerticalAffineTriangle

noncomputable section
open scoped UpperHalfPlane
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicGaussBonnet

/-- Actual Klein fan with genuine ideal vertices -I and I (the boundary points 0 and
infinity) and the original finite vertex K(p). No hyperbolic area is put in this hull. -/
def zeroInfinityKleinFan (p : ℍ) : Set ℂ := convexHull ℝ {-Complex.I, Complex.I, klein p}

theorem klein_re_pos_of_re_pos (p : ℍ) (hp : 0 < p.re) : 0 < (klein p).re :=
  div_pos (mul_pos (by norm_num) hp) (kleinDenom_pos p)

theorem zeroInfinity_lower_slope (p : ℍ) (hp : 0 < p.re) :
    ((klein p).im + 1) / (klein p).re = 2 * zeroInfinityRadius p := by
  have hd : p.re ^ 2 + p.im ^ 2 + 1 ≠ 0 := by positivity
  unfold klein zeroInfinityRadius kleinDenom
  dsimp only
  field_simp [hd, hp.ne']
  ring

theorem zeroInfinity_upper_slope (p : ℍ) (hp : 0 < p.re) :
    ((klein p).im - 1) / (klein p).re = -(1 / p.re) := by
  have hd : p.re ^ 2 + p.im ^ 2 + 1 ≠ 0 := by positivity
  unfold klein kleinDenom
  dsimp only
  field_simp [hd, hp.ne']
  ring

theorem zeroInfinity_affine_lower (p : ℍ) (hp : 0 < p.re) (w : ℂ) :
    affineSideHeight (-1) (klein p).re (klein p).im w =
      -1 + 2 * zeroInfinityRadius p * w.re := by
  unfold affineSideHeight
  rw [sub_neg_eq_add]
  calc
    _ = -1 + (((klein p).im + 1) / (klein p).re) * w.re := by ring
    _ = _ := by rw [zeroInfinity_lower_slope p hp]

theorem zeroInfinity_affine_upper (p : ℍ) (hp : 0 < p.re) (w : ℂ) :
    affineSideHeight 1 (klein p).re (klein p).im w = 1 - w.re / p.re := by
  unfold affineSideHeight
  calc
    _ = 1 + (((klein p).im - 1) / (klein p).re) * w.re := by ring
    _ = _ := by rw [zeroInfinity_upper_slope p hp]; ring

theorem zeroInfinityKleinFan_eq_affine (p : ℍ) (hp : 0 < p.re) :
    zeroInfinityKleinFan p = affineVerticalTriangle (-1) 1 (klein p).re (klein p).im := by
  rw [affineVerticalTriangle_eq_convexHull (-1) 1 _ _ (by norm_num)
    (klein_re_pos_of_re_pos p hp)]
  unfold zeroInfinityKleinFan
  congr 1
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  have h₁ : (⟨0, -1⟩ : ℂ) = -Complex.I := by apply Complex.ext <;> norm_num
  have h₂ : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
  have h₃ : (⟨(klein p).re, (klein p).im⟩ : ℂ) = klein p := rfl
  simp only [h₁, h₂, h₃]

theorem klein_zeroInfinity_lower_identity (p z : ℍ) :
    (klein z).im - (-1 + 2 * zeroInfinityRadius p * (klein z).re) =
      2 * (z.re ^ 2 + z.im ^ 2 - 2 * zeroInfinityRadius p * z.re) / kleinDenom z := by
  have hd : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  unfold klein kleinDenom
  dsimp only
  field_simp [hd]
  ring

theorem klein_zeroInfinity_upper_identity (p z : ℍ) (hp : 0 < p.re) :
    (1 - (klein z).re / p.re) - (klein z).im =
      2 * (p.re - z.re) / (p.re * kleinDenom z) := by
  have hd : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  unfold klein kleinDenom
  dsimp only
  field_simp [hd, hp.ne']
  ring

/-- Exact actual-object bridge for future fan decompositions: the closed geodesic triangle
is the original Klein preimage of the genuine two-ideal/one-finite Euclidean hull. -/
theorem closedZeroInfinityTriangle_eq_klein_preimage (p : ℍ) (hp : 0 < p.re) :
    closedZeroInfinityTriangle p = klein ⁻¹' zeroInfinityKleinFan p := by
  ext z
  rw [mem_preimage, zeroInfinityKleinFan_eq_affine p hp]
  rw [mem_closedZeroInfinityTriangle_iff]
  change (0 ≤ z.re ∧ z.re ≤ p.re ∧
    0 ≤ z.re ^ 2 + z.im ^ 2 - 2 * zeroInfinityRadius p * z.re) ↔
    0 ≤ (klein z).re ∧
      affineSideHeight (-1) (klein p).re (klein p).im (klein z) ≤ (klein z).im ∧
      (klein z).im ≤ affineSideHeight 1 (klein p).re (klein p).im (klein z)
  rw [zeroInfinity_affine_lower p hp, zeroInfinity_affine_upper p hp]
  have hre : 0 ≤ (klein z).re ↔ 0 ≤ z.re := by
    change 0 ≤ 2 * z.re / kleinDenom z ↔ _
    rw [le_div_iff₀ (kleinDenom_pos z)]
    constructor <;> intro h <;> linarith
  have hlo : -1 + 2 * zeroInfinityRadius p * (klein z).re ≤ (klein z).im ↔
      0 ≤ z.re ^ 2 + z.im ^ 2 - 2 * zeroInfinityRadius p * z.re := by
    rw [← sub_nonneg, klein_zeroInfinity_lower_identity, le_div_iff₀ (kleinDenom_pos z)]
    constructor <;> intro h <;> linarith
  have hhi : (klein z).im ≤ 1 - (klein z).re / p.re ↔ z.re ≤ p.re := by
    rw [← sub_nonneg, klein_zeroInfinity_upper_identity p z hp,
      le_div_iff₀ (mul_pos hp (kleinDenom_pos z))]
    constructor <;> intro h <;> linarith
  rw [hre, hlo, hhi]
  tauto

theorem klein_image_closedZeroInfinityTriangle (p : ℍ) (hp : 0 < p.re) :
    klein '' closedZeroInfinityTriangle p = ball (0 : ℂ) 1 ∩ zeroInfinityKleinFan p := by
  rw [closedZeroInfinityTriangle_eq_klein_preimage p hp]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one z, hz⟩
  · rintro ⟨hw, hf⟩
    let z := kleinHomeomorph.symm ⟨w, hw⟩
    have hz : klein z = w := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨w, hw⟩)
    exact ⟨z, by simpa only [mem_preimage, hz] using hf, hz⟩

/-- This is the original Poincare volume of the actual closed Klein fan preimage,
including both ideal vertices in its Euclidean hull and the true finite tangent angle. -/
theorem volume_zeroInfinityKleinFan (p : ℍ) (hp : 0 < p.re) :
    volume (klein ⁻¹' convexHull ℝ {-Complex.I, Complex.I, klein p}) =
      ENNReal.ofReal (Real.pi - zeroInfinityInteriorAngle p) := by
  change volume (klein ⁻¹' zeroInfinityKleinFan p) = _
  rw [← closedZeroInfinityTriangle_eq_klein_preimage p hp]
  exact volume_closedZeroInfinityTriangle p hp

end WP.Geometry.HyperbolicGaussBonnet
