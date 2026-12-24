import Papers.WP.Proof.Analysis.Painleve.GIKM.RayJunctionBoundaryCauchy
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourSmallNorm

/-! A matrix singular-integral equation on a finite junction of actual rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Filter MeasureTheory Set
open scoped BigOperators NNReal

private abbrev rayμ : Measure ℝ := volume.restrict (Ioi 0)

abbrev JunctionMatrixDensity (ι : Type*) : Type _ := Fin 2 → Fin 2 → ι → CauchyHalfRayL2

variable {ι : Type*} [Fintype ι]

/-- Right multiplication by the bounded matrix jump density on each ray. -/
def mulJunctionMatrixJump (u w : JunctionMatrixDensity ι) {q : ℝ≥0}
    (hw : ∀ i j r, ∀ᵐ x ∂rayμ, ‖w i j r x‖ ≤ q) : JunctionMatrixDensity ι :=
  fun i j r => ∑ k, mulContourDensity (u i k r) (w k j r) (hw k j r)

private lemma norm_mulJunctionMatrixJump_le (u w : JunctionMatrixDensity ι) {q : ℝ≥0}
    (hw : ∀ i j r, ∀ᵐ x ∂rayμ, ‖w i j r x‖ ≤ q) :
    ‖mulJunctionMatrixJump u w hw‖ ≤ 2 * (q : ℝ) * ‖u‖ := by
  have h₀ : 0 ≤ 2 * (q : ℝ) * ‖u‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i =>
    (pi_norm_le_iff_of_nonneg h₀).mpr fun j =>
      (pi_norm_le_iff_of_nonneg h₀).mpr fun r => ?_
  calc
    _ ≤ ∑ k, ‖mulContourDensity (u i k r) (w k j r) (hw k j r)‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 2, (q : ℝ) * ‖u‖ := by
      apply Finset.sum_le_sum
      intro k _
      have hEntry := (norm_le_pi_norm (u i k) r).trans
        ((norm_le_pi_norm (u i) k).trans (norm_le_pi_norm u i))
      exact (norm_mulContourDensity_le _ _ _).trans (mul_le_mul_of_nonneg_left hEntry q.coe_nonneg)
    _ = _ := by simp [mul_assoc]

omit [Fintype ι] in
private lemma mulJunctionMatrixJump_sub (u v w : JunctionMatrixDensity ι) {q : ℝ≥0}
    (hw : ∀ i j r, ∀ᵐ x ∂rayμ, ‖w i j r x‖ ≤ q) :
    mulJunctionMatrixJump (u - v) w hw =
      mulJunctionMatrixJump u w hw - mulJunctionMatrixJump v w hw := by
  funext i j r
  simp only [mulJunctionMatrixJump, Pi.sub_apply, mulContourDensity_sub, Finset.sum_sub_distrib]

variable [DecidableEq ι]

/-- Apply the lower boundary operator to each matrix entry. -/
def lowerJunctionMatrixProjection (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (u : JunctionMatrixDensity ι) : JunctionMatrixDensity ι :=
  fun i j => lowerJunctionCauchyProjection dir hDir hDistinct (u i j)

private lemma norm_lowerJunctionMatrixProjection_le (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (u : JunctionMatrixDensity ι)
    {M : ℝ} (hM : 0 ≤ M) (hRows : ∀ i, 1 + ∑ j, ‖dir i - dir j‖⁻¹ ≤ M) :
    ‖lowerJunctionMatrixProjection dir hDir hDistinct u‖ ≤ M * ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg u))).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg u))).mpr fun j => ?_
  exact (norm_lowerJunctionCauchyProjection_le dir hDir hDistinct _ hM hRows).trans
    (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (u i) j).trans (norm_le_pi_norm u i)) hM)

private lemma lowerJunctionMatrixProjection_sub (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (u v : JunctionMatrixDensity ι) :
    lowerJunctionMatrixProjection dir hDir hDistinct (u - v) =
      lowerJunctionMatrixProjection dir hDir hDistinct u -
        lowerJunctionMatrixProjection dir hDir hDistinct v := by
  funext i j
  simp only [lowerJunctionMatrixProjection, Pi.sub_apply, lowerJunctionCauchyProjection_sub]

/-- The matrix small-norm equation at a ray junction has a unique
L² correction and the explicit resolvent bound. -/
theorem existsUnique_junction_matrix_small_norm_correction (dir : ι → ℂ)
    (hDir : ∀ i, ‖dir i‖ = 1) (hDistinct : Function.Injective dir)
    (w : JunctionMatrixDensity ι) {M q : ℝ≥0}
    (hRows : ∀ i, 1 + ∑ j, ‖dir i - dir j‖⁻¹ ≤ M)
    (hSmall : 2 * M * q < 1)
    (hw : ∀ i j r, ∀ᵐ x ∂rayμ, ‖w i j r x‖ ≤ q) :
    ∃! u : JunctionMatrixDensity ι,
      u = lowerJunctionMatrixProjection dir hDir hDistinct (w + mulJunctionMatrixJump u w hw) ∧
        ‖u‖ ≤ (M : ℝ) * ‖w‖ / (1 - 2 * (M : ℝ) * (q : ℝ)) := by
  have hContraction : M * (2 * q) < 1 := by simpa [mul_left_comm, mul_comm] using hSmall
  have h := existsUnique_contour_small_norm_correction
    (lowerJunctionMatrixProjection dir hDir hDistinct) (fun u => mulJunctionMatrixJump u w hw)
    w hContraction (lowerJunctionMatrixProjection_sub dir hDir hDistinct)
    (fun u v => mulJunctionMatrixJump_sub u v w hw)
    (fun u => norm_lowerJunctionMatrixProjection_le dir hDir hDistinct u M.coe_nonneg hRows)
    (fun u => by simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using
      norm_mulJunctionMatrixJump_le u w hw)
  have hMul : (M : ℝ) * (2 * (q : ℝ)) = 2 * (M : ℝ) * (q : ℝ) := by ring
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, hMul] using h

/-- Apply the upper boundary operator to each matrix entry. -/
def upperJunctionMatrixProjection (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (u : JunctionMatrixDensity ι) : JunctionMatrixDensity ι :=
  fun i j => upperJunctionCauchyProjection dir hDir hDistinct (u i j)

/-- The affine boundary traces of the fixed point satisfy the exact
right-multiplicative matrix jump in L². -/
theorem junction_matrix_small_norm_fixed_point_jump (dir : ι → ℂ)
    (hDir : ∀ i, ‖dir i‖ = 1) (hDistinct : Function.Injective dir)
    (u w : JunctionMatrixDensity ι) {q : ℝ≥0}
    (hw : ∀ i j r, ∀ᵐ x ∂rayμ, ‖w i j r x‖ ≤ q)
    (hu : u = lowerJunctionMatrixProjection dir hDir hDistinct (w + mulJunctionMatrixJump u w hw)) :
    upperJunctionMatrixProjection dir hDir hDistinct (w + mulJunctionMatrixJump u w hw) =
      u + w + mulJunctionMatrixJump u w hw := by
  let p := w + mulJunctionMatrixJump u w hw
  have hJump : upperJunctionMatrixProjection dir hDir hDistinct p -
      lowerJunctionMatrixProjection dir hDir hDistinct p = p := by
    funext i j
    change upperJunctionCauchyProjection dir hDir hDistinct (p i j) -
        lowerJunctionCauchyProjection dir hDir hDistinct (p i j) = p i j
    exact upper_sub_lowerJunctionCauchyProjection dir hDir hDistinct (p i j)
  calc
    _ = p + lowerJunctionMatrixProjection dir hDir hDistinct p := sub_eq_iff_eq_add.mp hJump
    _ = _ := by rw [← hu]; dsimp [p]; abel

end WP.Analysis.PainleveCauchyActual
