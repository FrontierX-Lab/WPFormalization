import Papers.WP.Proof.Geometry.ConjugateTubeArea
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric Topology

namespace WP.Geometry.HyperbolicCompactCore
open HyperbolicModel Axial Classification CyclicCoordinates Uniqueness

/-- Exact transverse growth of the displacement of a genuine diagonal
hyperbolic isometry in the original upper-half-plane metric. -/
theorem cosh_diagonal_displacement (L : ℝ) (z : ℍ) :
    Real.cosh (dist z (diagonal L • z)) =
      Real.cosh L + (Real.cosh L - 1) * (z.re / z.im) ^ 2 := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [diagonal_smul, UpperHalfPlane.pos_real_re, UpperHalfPlane.pos_real_im,
    Real.cosh_eq, Real.exp_neg]
  field_simp [Real.exp_ne_zero L,z.im_ne_zero]
  ring

/-- The same exact displacement identity for every real hyperbolic matrix,
including negative trace, using its constructed actual conjugating frame. -/
theorem cosh_hyperbolic_displacement (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    Real.cosh (dist z (A • z)) = Real.cosh (translationLength A) +
      (Real.cosh (translationLength A) - 1) * (coordinates A hA z).1 ^ 2 := by
  rw [displacement_via_conjugator,cosh_diagonal_displacement,
    translationLength_eq_traceLength A hA]
  rfl

/-- All actual integer powers remain in the same constructed frame; this
identity holds pointwise on the whole upper half plane. -/
theorem normalized_hyperbolic_power_action (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (n : ℤ) (z : ℍ) :
    (conjugator A hA)⁻¹ • (A ^ n • z) =
      diagonal ((n : ℝ) * translationLength A) • ((conjugator A hA)⁻¹ • z) := by
  apply planeCoordinates.injective
  rw [planeCoordinates_diagonal]
  exact coordinates_zpow A hA n z

/-- Exact displacement of a positive power in the original generator's
coordinates, without assuming a separately supplied axis. -/
theorem cosh_hyperbolic_pow_displacement (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (m : ℕ) (z : ℍ) :
    Real.cosh (dist z (A ^ m • z)) = Real.cosh ((m : ℝ) * translationLength A) +
      (Real.cosh ((m : ℝ) * translationLength A) - 1) * (coordinates A hA z).1 ^ 2 := by
  have hd := (isometry_smul ℍ (conjugator A hA)⁻¹).dist_eq z (A ^ m • z)
  have hp : (conjugator A hA)⁻¹ • (A ^ m • z) =
      diagonal ((m : ℝ) * translationLength A) • ((conjugator A hA)⁻¹ • z) := by
    simpa only [zpow_natCast,Int.cast_natCast] using normalized_hyperbolic_power_action A hA m z
  rw [← hd,hp,cosh_diagonal_displacement]
  rfl

/-- Taking a positive primitive root of an actual hyperbolic element does
not increase displacement at any point. -/
theorem hyperbolic_displacement_le_pow (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (m : ℕ) (hm : 0 < m) (z : ℍ) :
    dist z (A • z) ≤ dist z (A ^ m • z) := by
  have hL := translationLength_pos A hA
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : Real.cosh (translationLength A) ≤ Real.cosh ((m : ℝ) * translationLength A) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_pos hL,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hL.le)]
    nlinarith
  have hcosh : Real.cosh (dist z (A • z)) ≤ Real.cosh (dist z (A ^ m • z)) := by
    rw [cosh_hyperbolic_displacement A hA,cosh_hyperbolic_pow_displacement A hA]
    nlinarith [sq_nonneg (coordinates A hA z).1]
  simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hcosh

end WP.Geometry.HyperbolicCompactCore
