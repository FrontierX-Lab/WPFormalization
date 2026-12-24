import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereVolumeRate
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusComplete
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereVolumeBounds
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryVolume
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SphereBoundaryRemainder
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.SmallBoundary
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.NoComplement
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusProof
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EvaluationProof
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralProof
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EnvelopeProof
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.LengthSimplex
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointAuxiliary
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointProof
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseUniformShift
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualDenseScaleCompletion
import Papers.WP.Proof.Statements.V5.DenseGeometry.ScalarDefinitions
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCompactMoment
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.Convolution
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.Factorials
import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Papers.WP.Proof.Geometry.Bridge

/-! Faithful scalar statements for the dense branch. Temporary theorem admissions
initialize statements only. Definitions below are explicit expressions; none
postulates a geometric realization or any new comparison law. -/
noncomputable section
namespace WP.V5.DenseGeometry
open WP.RandomGeometry Filter Set Asymptotics MeasureTheory
open scoped Topology BigOperators
universe u v

/-- The unnumbered M2 identity, including summability and the removable endpoint. -/
theorem super_moment_identity (P : PsiTheory) :
    (∀ x ∈ Ico (0 : ℝ) xCritical,
      Summable (fun j : ℕ => Real.rpow ((j : ℝ) + 1) 2 *
        generalPlanarTypeWeight P (j + 2) x)) ∧
    ContinuousOn (areaMoment P 2) (Ico (0 : ℝ) xCritical) ∧
    areaMoment P 2 0 = 1 ∧
    (∀ x ∈ Ioo (0 : ℝ) xCritical,
      areaMoment P 2 x = 2 * eulerMinusIdentity
        (eulerMinusIdentity (markedF P 0 1)) x / x ^ 2 ∧
      areaMoment P 2 x = 2 / a (inverseY x) - 2 * inverseY x / x +
        generalPlanarTotalWeight P x) ∧
    Tendsto (areaMoment P 2) (𝓝[<] xCritical) atTop := by
  exact WP.V5.DenseM2.super_moment_identity_proved P

/-- The remaining compact-saddle and exponential-tail clauses of the M2 discussion.
All constants precede the genus, cusp count and type variables. -/
theorem super_compact_weight_tail (P : PsiTheory) :
    (∀ M : ℝ, 0 < M → ∃ xbar ∈ Ico (0 : ℝ) xCritical,
      ∀ g n : ℕ, 2 ≤ g → 1 ≤ n → (n : ℝ) ≤ M * (g : ℝ) →
        primitiveSaddleX g n ∈ Icc (0 : ℝ) xbar) ∧
    (∀ xbar ∈ Ico (0 : ℝ) xCritical, ∃ C q : ℝ,
      0 < C ∧ q ∈ Ioo (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) xbar,
      ∀ k : ℕ, 2 ≤ k → generalPlanarTypeWeight P k x ≤ C * q ^ k) := by
  exact WP.V5.DenseM2.super_compact_weight_tail_proved P

/-- Equation 18.4 with its constants, Q/q_g and the general moment estimate. -/
theorem dense_scales (P : PsiTheory) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    IsEquivalent atTop (fun g => denseEpsilon g (n g))
      (fun g => 5 * (g : ℝ) / (2 * (n g : ℝ))) ∧
    IsEquivalent atTop (fun g => areaMoment P 2 (primitiveSaddleX g (n g)))
      (fun g => Real.sqrt (2 / ((xCritical / y₀) * xCritical)) *
        Real.rpow (denseEpsilon g (n g)) (-1 / 2 : ℝ)) ∧
    IsEquivalent atTop (fun g => denseS P g (n g))
      (fun g => Real.rpow (y₀ / 5) (1 / 4 : ℝ) / (2 * Real.pi) *
        Real.rpow (n g : ℝ) (3 / 4 : ℝ) * Real.rpow (g : ℝ) (-1 / 4 : ℝ)) ∧
    Tendsto (fun g => denseQ g (n g) / pantsScale g (n g)) atTop (𝓝 1) ∧
    IsEquivalent atTop (fun g => supercriticalScale P g (n g))
      (fun g => physicalP * denseS P g (n g)) ∧
    (∀ a : ℝ, 2 ≤ a →
      (fun g => areaMoment P a (primitiveSaddleX g (n g))) =O[atTop]
        (fun g => Real.rpow (denseEpsilon g (n g)) (-(a - 3 / 2)))) := by
  exact WP.V5.DensePositiveMoments.dense_scales_proved P n hn

/-- Equation P.1 retains the model centre and a uniform O(1/epsilon) shift window.
No identity with the exact coefficient-law mean is added. -/
theorem dense_coefficient_shifts (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) :
    ∀ C : ℝ, 0 < C → ∀ e : ℝ, 0 < e → ∀ᶠ g : ℕ in atTop,
      ∀ u : ℕ, (u : ℝ) ≤ C / denseEpsilon g (n g) →
      |realCoeff (iteratedDeriv 1 (Phi P g)) (n g - 1 - u) /
        (realCoeff (iteratedDeriv 1 (Phi P g)) (n g - 1) *
          primitiveSaddleX g (n g) ^ u) - 1| ≤ e := by
  intro C hC e he
  simpa only [WP.V5.DenseShifts.shiftedRatio, mul_comm] using
    WP.V5.DenseShifts.dense_shifts_uniform P n hn C e he

/-- Q.1's endpoint auxiliary bounds also hold at the tilted radius x exp(v).
The existential tilt constant is uniform and precedes x and v. -/
theorem endpoint_auxiliary_bounds :
    ∃ c C tilt x₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < tilt ∧
      0 < x₀ ∧ x₀ < xCritical ∧ ∀ x ∈ Ioo x₀ xCritical,
      ∀ v ∈ Icc (0 : ℝ) (tilt * (1 - x / xCritical)),
        x * Real.exp v < xCritical ∧ EndpointBounds c C (x * Real.exp v) := by
  exact endpoint_auxiliary_bounds_proved

/-- Equation R.12, uniform in every integer D>=w>=1. -/
theorem cusp_penalty_convolution :
    ∃ C : ℝ, 0 < C ∧ ∀ D w : ℕ, 1 ≤ w → w ≤ D →
      gammaCompositionSum D w ≤ C ^ w * Real.sqrt ((w : ℝ) / (D : ℝ)) *
        Real.Gamma ((D - w : ℕ) + 1 : ℝ) := by
  exact cusp_penalty_convolution_proved

/-- The inequality and exceptional exact ratio in R.13. The arithmetic
hypotheses make every natural subtraction the intended nonnegative integer. -/
theorem cusp_penalty_factorials :
    (∀ l q H w : ℕ, 2 ≤ q → 1 ≤ w → 3 ≤ l + q → q + w ≤ H + 2 →
      (Real.Gamma ((l + q - 2 : ℕ) + 1 : ℝ) *
          Real.Gamma ((H + 2 - q - w : ℕ) + 1 : ℝ) /
          ((l.factorial : ℝ) * Real.Gamma ((H : ℝ) + 1)) =
        cuspPenaltyFactorialRatio l q H w) ∧
      cuspPenaltyFactorialRatio l q H w ≤
        (2 : ℝ) ^ (l + q - 2) * ((q - 2).factorial : ℝ) *
          ((H + 2 - q - w).factorial : ℝ) / (H.factorial : ℝ) ∧
      (2 : ℝ) ^ (l + q - 2) * ((q - 2).factorial : ℝ) *
          ((H + 2 - q - w).factorial : ℝ) / (H.factorial : ℝ) ≤
        (2 : ℝ) ^ (l + q - 2)) ∧
    (∀ l H : ℕ, 2 ≤ l → cuspPenaltyFactorialRatio l 1 H 1 = 1 / (l : ℝ)) := by
  exact cusp_penalty_factorials_proved

/-- The full boundary-length simplex before any coarse factorial estimate. -/
def weightedLengthSimplexIntegral (r : ℕ) (L : ℝ) : ℝ :=
  ∫ ell : Fin r → ℝ in {ell | (∀ i, 0 ≤ ell i) ∧ (∑ i, ell i) ≤ L},
    Real.exp (∑ i, ell i) * ∏ i, ell i

/-- Equation R.7's scalar integral bound for every positive boundary count. -/
theorem cusp_penalty_length (r d : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (u : ℝ) (hu : 0 ≤ u) :
    weightedLengthSimplexIntegral r (4 * Real.pi * u * (d : ℝ)) ≤
      Real.exp (4 * Real.pi * u * (d : ℝ)) *
      (4 * Real.pi * u * (d : ℝ)) ^ (2 * r) / ((2 * r).factorial : ℝ) := by
  exact LengthSimplex.weighted_length_bound r hr _ (by positivity)

/-- The exact genus-zero boundary comparison of HT Lemma 2.4, not merely
its weaker exponential envelope. This retains the same existing WP geometry. -/
theorem htsphere_boundary_volume (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) (N : ℕ) (hN : 3 ≤ N)
    (L : Fin N → ℝ) (hL : ∀ i, 0 ≤ L i) :
    External.cuspVolume G 0 N ≤ External.wpVolume G 0 N L ∧
    External.wpVolume G 0 N L ≤ External.cuspVolume G 0 N *
      ∏ i, (if L i = 0 then 1 else Real.sinh (L i / 2) / (L i / 2)) := by
  exact htsphere_boundary_volume_proved P G N hN L hL

/-- HT Theorem 2.2 in the same physical P and critical-radius normalization.
Finite stable small-index two-sided bounds remain a separate consequence. -/
theorem htsphere_volume (P : PsiTheory) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
      |volumeModel P 0 N /
          (physicalP ^ (N - 3) * (N.factorial : ℝ) *
            Real.rpow ((N : ℝ) + 1) (-7 / 2 : ℝ) * xCritical ^ (-(N : ℤ))) - B|
        ≤ C / (N : ℝ) := by
  exact htsphere_volume_proved P



/-- The compact-density positive-genus estimate of Appendix L. Its constants
precede all genera, boundary counts, cusp allocations and small tilts. -/
theorem super_positive_genus_allocation (P : PsiTheory) :
    ∀ M : ℝ, 0 < M → ∃ C c v₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < v₀ ∧
      ∃ g₀ n₀ : ℕ, ∀ g n : ℕ, g₀ ≤ g → n₀ ≤ n → (n : ℝ) ≤ M * (g : ℝ) →
      ∀ i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i + j + r = g + 1 →
      complexity i r ≤ complexity j r → ∀ v ∈ Icc (0 : ℝ) v₀,
      Real.exp (v * (complexity i r : ℝ)) * tiltedGenusAllocation P g n i j r v ≤
        C ^ r / (g : ℝ) * Real.exp (-c * (complexity i r : ℝ)) /
          Real.sqrt (complexity i r : ℝ) := by
  exact super_positive_genus_allocation_proved P

/-- Equation R.9, including both coefficient-positivity and compact-tilt bounds.
Stable genus zero with r>=3 is retained by the explicit complexity constraint. -/
theorem cusp_penalty_central (P : PsiTheory) :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, ∀ h r : ℕ, 1 ≤ r → 1 ≤ complexity h r →
      ∀ theta ∈ Icc (0 : ℝ) 1,
      truncatedMarkedF P h r theta x ≤
        Real.exp (theta * (complexity h r : ℝ)) * markedF P h r (x * Real.exp (-1)) ∧
      Real.exp (theta * (complexity h r : ℝ)) * markedF P h r (x * Real.exp (-1)) ≤
        C ^ (complexity h r) * (4 : ℝ) ^ (-(h : ℤ)) *
          Real.Gamma ((complexity h r : ℝ) + 1) := by
  exact cusp_penalty_central_proved P

/-- Equation R.10 retains all complementary markings and the one-marking
parent lower bound in the SAME endpoint rho,Z normalization. -/
theorem cusp_penalty_envelope (P : PsiTheory) :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∃ g₀ : ℕ, ∀ x ∈ Ioo x₀ xCritical,
      (∀ i p : ℕ, 1 ≤ p → 1 ≤ complexity i p →
        markedF P i p x ≤ C ^ p * (4 : ℝ) ^ (-(i : ℤ)) *
          Real.Gamma (complexity i p : ℝ) / Real.sqrt (complexity i p : ℝ) *
          endpointZ x ^ (-(complexity i p : ℤ)) *
          Real.rpow (endpointRho x) ((p : ℝ) / 2)) ∧
      (∀ g : ℕ, g₀ ≤ g → 1 ≤ g →
        c * (4 : ℝ) ^ (-(g : ℤ)) *
          Real.Gamma (2 * (g : ℝ) - 1) / Real.sqrt (2 * (g : ℝ) - 1) *
          Real.rpow (endpointZ x) (-(2 * (g : ℝ) - 1)) *
          Real.sqrt (endpointRho x) ≤ markedF P g 1 x) := by
  exact cusp_penalty_envelope_proved P

/-- Equation R.11 after the exact topology exponents have been identified.
The constraints p_star>=1 and 2v+p_star<=r are the source w>=1 sector. -/
theorem cusp_penalty_endpoint :
    ∃ C x₀ : ℝ, 0 < C ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ x ∈ Ioo x₀ xCritical, ∀ h v p_star r : ℕ,
      1 ≤ p_star → 2 * v + p_star ≤ r →
      endpointZ x ^ (2 * (h + v) + p_star - 1) *
        Real.rpow (endpointRho x) (((p_star : ℝ) - 1) / 2) ≤
        C ^ (h + r) * Real.rpow (1 - x / xCritical)
          ((5 / 2 : ℝ) * ((h : ℝ) + (v : ℝ)) + (3 / 2 : ℝ) * ((p_star : ℝ) - 1)) := by
  exact cusp_penalty_endpoint_proved


/-- Equation R.8 uses only the exact series and the parent's central point mass.
It neither assumes nor proves the mapping-class orbit identification in R.5--R.6. -/
theorem cusp_penalty_evaluation (P : PsiTheory) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) →
      ∀ h l v w : ℕ, ∀ p genera : Fin w → ℕ,
      (∀ i, 1 ≤ p i ∧ 1 ≤ complexity (genera i) (p i)) →
      1 ≤ complexity h (l + 2 * v + ∑ i, p i) →
      1 ≤ l + 2 * v + ∑ i, p i →
      g + l + v + w = h + (∑ i, genera i) + (l + 2 * v + ∑ i, p i) →
      ∀ theta ∈ Icc (0 : ℝ) 1,
      allocationCoefficientFactor P g n h l v w p genera theta ≤
        C * allocationSaddleValue P g n h l v w p genera theta := by
  exact cusp_penalty_evaluation_proved P

/-- Equation R.14, uniform in all ordered positive boundary data and every
allowed central genus. The finite genus sum retains precisely the source Euler
relation and the positive d_i condition before any inequality enlarges it. -/
theorem cusp_penalty_genus_sum (P : PsiTheory) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) →
      ∀ h l v w : ℕ, 1 ≤ w → ∀ p : Fin w → ℕ, (∀ i, 1 ≤ p i) →
      1 ≤ complexity h (l + 2 * v + ∑ i, p i) →
      ∀ theta ∈ Icc (0 : ℝ) 1,
      allocationGenusSum P g n h l v w p theta ≤
        C * (n : ℝ) * parentSigma g n * C ^ (l + 2 * v + (∑ i, p i) + h) *
          Real.rpow (denseEpsilon g n)
            ((5 / 2 : ℝ) * ((h : ℝ) + (v : ℝ)) +
              (3 / 2 : ℝ) * (((∑ i, p i : ℕ) : ℝ) - 1)) := by
  exact cusp_penalty_genus_sum_proved P


/-- The scalar upper inequality displayed in R.15. Its identification with the
summed r=1,2 sector uses the separate original cut-integration proof. -/
theorem cusp_penalty_small_boundary_scalar :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) → ∀ u : ℝ, 0 ≤ u →
      (n : ℝ) * parentSigma g n * Real.rpow (denseEpsilon g n) (5 / 2 : ℝ) *
        u ^ 2 / (2 * (g : ℝ) - 2) ^ 2 ≤ C * u ^ 2 / Real.sqrt (n : ℝ) := by
  exact cusp_penalty_small_boundary_scalar_proved

/-- The scalar upper inequality displayed in R.16, for any fixed base B>0.
Thresholds may depend on that fixed base, never on g,n or u. The w=0 orbit
sector identification remains a separate original geometric argument. -/
theorem cusp_penalty_no_positive_complement_scalar (B : ℝ) (hB : 0 < B) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ g₀ : ℕ, ∀ g n : ℕ,
      g₀ ≤ g → K * (g : ℝ) ≤ (n : ℝ) → ∀ u : ℝ, 0 ≤ u →
      (n : ℝ) * parentSigma g n * B ^ g *
        Real.rpow (denseEpsilon g n) ((5 / 2 : ℝ) * (g : ℝ) - 3 / 2) * u ^ 2 ≤
        C * u ^ 2 / Real.sqrt (n : ℝ) := by
  exact cusp_penalty_no_positive_complement_scalar_proved B hB



/-- The full stable-index consequence included in the HT volume input.
The same constants work for every stable N>=3, including all small indices,
and every existing WP realization of the fixed numerical intersection theory. -/
theorem htsphere_volume_two_sided (P : PsiTheory) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, 3 ≤ N →
        0 < volumeModel P 0 N ∧
        c * sphereLeadingScale N ≤ volumeModel P 0 N ∧
        volumeModel P 0 N ≤ C * sphereLeadingScale N) ∧
      (∀ G : External.WeilPeterssonGeometry.{u,v} P, ∀ N : ℕ, 3 ≤ N →
        0 < External.cuspVolume G 0 N ∧
        c * sphereLeadingScale N ≤ External.cuspVolume G 0 N ∧
        External.cuspVolume G 0 N ≤ C * sphereLeadingScale N) := by
  exact htsphere_volume_two_sided_proved P


/-- The full bounded-length consequence of HT Lemma 2.4 used in O.1.
For each fixed bound L0 the constant precedes N and physical length L;
all stable small N are retained and both signs of the bound are explicit. -/
theorem htsphere_boundary_quadratic_remainder (P : PsiTheory)
    (G : External.WeilPeterssonGeometry.{u,v} P) :
    ∀ L₀ : ℝ, 0 ≤ L₀ → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 3 ≤ N → ∀ L ∈ Icc (0 : ℝ) L₀,
        0 ≤ 1 - External.cuspVolume G 0 N /
          External.wpVolume G 0 N (oneBoundaryLengths N L) ∧
        1 - External.cuspVolume G 0 N /
          External.wpVolume G 0 N (oneBoundaryLengths N L) ≤ C * L ^ 2 := by
  exact htsphere_boundary_quadratic_remainder_proved P G

end WP.V5.DenseGeometry
