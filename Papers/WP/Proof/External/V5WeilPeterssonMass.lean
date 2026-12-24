import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Papers.WP.Proof.External.HyperbolicCurveGeometry

/-!
# Task2: WP normalization statements

These statements quantify the existing explicit classical WP realization data.
They neither construct the moduli orbifold nor identify an arbitrary measure
with its WP measure. The latter realization remains a separate obligation.
The original cusp-positivity admission is discharged by the exact
volume/KMZ bridge and positivity in the numerical psi theory, for the same
given geometry and every stable cusped type, including (1,1).
-/

noncomputable section

universe u v

namespace WP.External.V5

open MeasureTheory

/-- Task2 initialization of v5:ext:wp-positive-finite-cusped.
Mirzakhani, Invent. Math. 167 (2007), Theorems 1.1/6.1; the standard
orbifold (1,1) correction is recorded in JAMS 20 (2007), pp.3–4.
The proof uses the existing exact geometric/numerical identification and
numerical positivity. All data remain the same given geometric realization. -/
theorem wp_cusp_volume_positive (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ)
    (hst : Stable g n) (hn : 1 ≤ n) : 0 < cuspVolume G g n := by
  exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hst hn

/-- The full positive-finite cusp mass, with no asymptotic restriction on genus. -/
theorem wp_cusp_mass_positive_finite (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ)
    (hst : Stable g n) (hn : 1 ≤ n) :
    0 < cuspVolume G g n ∧ G.wpMeasure g n (fun _ => 0) Set.univ ≠ ⊤ := by
  exact WP.V5.CoefficientsVolume.actual_cusp_mass_positive_finite P G g n hst hn

/-- The actual normalization formula for the given WP-family measure is a
probability once its classical positive finite mass has been supplied. -/
theorem wp_probability_of_stable_cusped (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g n : ℕ)
    (hst : Stable g n) (hn : 1 ≤ n) :
    IsProbabilityMeasure (wpProbability G g n) := by
  exact WP.V5.CoefficientsVolume.actual_wp_probability P G g n hst hn

end WP.External.V5

namespace WP.V5.Conventions

/-- Stability is interpreted in the integers, including stable genus-zero types. -/
theorem stable_iff_integer (g n : ℕ) :
    Stable g n ↔ 0 < 2 * (g : ℤ) - 2 + n := by
  unfold Stable
  omega

/-- Casting the natural complexity does not truncate the genus-zero subtraction. -/
theorem complexity_cast_integer (g n : ℕ) (hst : Stable g n) :
    (complexity g n : ℤ) = 2 * (g : ℤ) - 2 + n := by
  unfold Stable complexity at *
  omega

/-- On stable types, the numerical dimension is the exact signed expression. -/
theorem dimension_cast_integer (g n : ℕ) (hst : Stable g n) :
    (dimension g n : ℤ) = 3 * (g : ℤ) - 3 + n := by
  unfold Stable dimension at *
  omega

end WP.V5.Conventions
