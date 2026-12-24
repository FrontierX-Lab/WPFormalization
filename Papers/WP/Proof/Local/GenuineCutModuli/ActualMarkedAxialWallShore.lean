import Papers.WP.Proof.Local.GenuineCutModuli.MarkedWallRaySlope
import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity

/-! The actual pairwise shore sign of two named lifted axial walls under
an arbitrary original oriented deck marking. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)
open WP.V5.Local.FN

/-- A genuine lifted axis lying off the normalized wall has the strict
sign of either nonzero ideal coefficient throughout its entire trace. -/
theorem actual_axis_shore_of_first_column (P : SL(2,ℝ))
    (hP : P 0 0*P 1 0 ≠ 0) (hOff : ∀ t : ℝ, (P • axis t).re ≠ 0) (t : ℝ) :
    0 < (P 0 0*P 1 0)*(P • axis t).re := by
  let a := P 0 0*P 1 0
  have h := mobiusDilationSlope_signed_atTop P (axis 0) hP
  obtain ⟨s,hs⟩ := (h.eventually_gt_atTop 0).exists
  have hEq : axis s = (⟨Real.exp s, Real.exp_pos s⟩ : {x : ℝ // 0 < x}) • axis 0 := by
    rw [← diagonal_smul,diagonal_axis,zero_add]
  have hPos : 0 < a*(P • axis s).re := by
    change 0 < a*mobiusDilationSlope P (axis 0) s at hs
    unfold mobiusDilationSlope at hs
    rw [← hEq,← mul_div_assoc] at hs
    exact (div_pos_iff.mp hs).resolve_right (fun h => (P • axis s).im_pos.not_gt h.2) |>.1
  have hCont : Continuous (fun t : ℝ => a*(P • axis t).re) :=
    continuous_const.mul (UpperHalfPlane.continuous_re.comp
      ((isometry_smul ℍ P).continuous.comp isometry_axis.continuous))
  have hSign := same_strict_sign isPreconnected_univ _ hCont.continuousOn
    (fun t _ => mul_ne_zero hP (hOff t)) s t (mem_univ _) (mem_univ _)
  exact (hSign.resolve_right (fun h => h.1.not_gt hPos)).2

/-- Pairwise original wall shores compare with the signed period even
when the marking bends the actual walls. The chosen auxiliary ray is
parametrized in its expanding direction in both frames. -/
theorem marked_original_paired_axial_wall_shore
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F) (L B L' B' : ℝ)
    (hL : 0 < L) (hB : B ≠ 0) (hL' : 0 < L') (hB' : 0 < B')
    (hP : ∀ z : ℍ, F (diagonal L • z) = diagonal B • F z)
    (P Q : SL(2,ℝ))
    (hStep : ∀ z : ℍ, F (P • (diagonal L' • z)) =
      Q • (diagonal B' • (Q⁻¹ • F (P • z))))
    (hOffP : ∀ t : ℝ, (P • axis t).re ≠ 0) (hOffQ : ∀ t : ℝ, (Q • axis t).re ≠ 0)
    (hP₀ : P 0 0*P 1 0 ≠ 0) (p q : ℝ) :
    0 < B*(P • axis p).re*(Q • axis q).re := by
  let x := axis 0
  let y := Q⁻¹ • F (P • x)
  have hDia0 : diagonal 0 = 1 := by
    apply Subtype.ext
    rw [diagonal_val]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hIter (n : ℕ) : F (P • (diagonal ((n : ℝ)*L') • x)) = Q • (diagonal ((n : ℝ)*B') • y) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,hDia0,one_smul,y,smul_inv_smul]
    | succ n ih =>
      rw [show ((n+1 : ℕ) : ℝ)*L' = L'+(n : ℝ)*L' by push_cast; ring,
        show ((n+1 : ℕ) : ℝ)*B' = B'+(n : ℝ)*B' by push_cast; ring,
        diagonal_add L' ((n : ℝ)*L'),diagonal_add B' ((n : ℝ)*B'),mul_smul,mul_smul,
        hStep,ih,inv_smul_smul]
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hCoeff := normalized_marking_ray_column_sign F hF L B hL hB
    (by simpa only [diagonal_smul] using hP) P Q x y (fun n : ℕ => (n : ℝ)*L')
    (fun n : ℕ => (n : ℝ)*B') (hN.atTop_mul_const hL') (hN.atTop_mul_const hB')
    (by simpa only [diagonal_smul] using hIter) hP₀
  let a := P 0 0*P 1 0
  let b := Q 0 0*Q 1 0
  have hQ₀ : b ≠ 0 := by
    intro he
    change 0 < (B*a)*b at hCoeff
    rw [he,mul_zero] at hCoeff
    exact (lt_irrefl 0) hCoeff
  have hS := actual_axis_shore_of_first_column P hP₀ hOffP p
  have hT := actual_axis_shore_of_first_column Q hQ₀ hOffQ q
  have h := mul_pos (mul_pos hCoeff hS) hT
  change 0 < ((B*a*b)*(a*(P • axis p).re))*(b*(Q • axis q).re) at h
  rw [show ((B*a*b)*(a*(P • axis p).re))*(b*(Q • axis q).re) =
    (B*(P • axis p).re*(Q • axis q).re)*(a^2*b^2) by ring] at h
  exact ((mul_pos_iff.mp h).resolve_right (fun h => (mul_nonneg (sq_nonneg a) (sq_nonneg b)).not_gt h.2)).1

end WP.Geometry.HyperbolicBoundary
