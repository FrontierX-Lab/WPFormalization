import Papers.WP.Proof.Geometry.Sampling.Transfer

/-! Continuous tests for finite unions of balls and the anchored matrix. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Filter
open scoped ENNReal Topology
namespace WP.V5.MeasuredGeometry.Sampling

variable {k : ℕ}

def ramp (r t : ℝ) : ℝ := max 0 (min 1 ((t - r) / r))

theorem ramp_bounds (r t : ℝ) : ramp r t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def covered (r : ℝ) (s : Finset (Fin k)) (x : Fin k → ℝ) : ℝ :=
  1 - ∏ i ∈ s, ramp r (x i)

theorem covered_bounds (r : ℝ) (s : Finset (Fin k)) (x : Fin k → ℝ) :
    covered r s x ∈ Icc (0 : ℝ) 1 := by
  have h0 (i : Fin k) (_ : i ∈ s) := (ramp_bounds r (x i)).1
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀ h0 (fun i _ => (ramp_bounds r (x i)).2)),
    sub_le_self _ (Finset.prod_nonneg h0)⟩

theorem covered_one {r : ℝ} (hr : 0 < r) {s : Finset (Fin k)} {x : Fin k → ℝ}
    (i : Fin k) (hi : i ∈ s) (hd : x i < r) : covered r s x = 1 := by
  have hz : ramp r (x i) = 0 :=
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd.le) hr.le))
  rw [covered, Finset.prod_eq_zero hi hz, sub_zero]

theorem covered_zero {r : ℝ} (hr : 0 < r) {s : Finset (Fin k)} {x : Fin k → ℝ}
    (h : ∀ i ∈ s, 2 * r ≤ x i) : covered r s x = 0 := by
  have ho (i) (hi : i ∈ s) : ramp r (x i) = 1 := by
    have h1 : 1 ≤ (x i - r) / r := (le_div_iff₀ hr).mpr (by linarith [h i hi])
    rw [ramp, min_eq_left h1, max_eq_right zero_le_one]
  rw [covered, Finset.prod_eq_one ho, sub_self]

def profiles (r : ℝ) (D : SampledMatrix k) (i : Option (Finset (Fin k)))
    (z : SampledMatrix k × (Fin k → ℝ)) : ℝ :=
  i.elim (min 1 (dist z.1 D)) (fun s => covered r s z.2)

theorem profiles_unit (r : ℝ) (D : SampledMatrix k) (i : Option (Finset (Fin k)))
    (z : SampledMatrix k × (Fin k → ℝ)) : profiles r D i z ∈ Icc (0 : ℝ) 1 := by
  cases i with
  | none => exact ⟨le_min zero_le_one dist_nonneg, min_le_left _ _⟩
  | some s => exact covered_bounds _ _ _

def cutoffs (r : ℝ) (D : SampledMatrix k) : Tests k (Option (Finset (Fin k))) where
  val i := BoundedContinuousFunction.ofNormedAddCommGroup (profiles r D i)
    (by
      unfold profiles
      cases i <;> simp only [Option.elim_none, Option.elim_some, covered, ramp]
      all_goals fun_prop) 1 (by
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (profiles_unit r D i z).1]
      exact (profiles_unit r D i z).2)
  bound := profiles_unit r D

def mass (X : PolishPointedProbability) (p : Fin k → X) (r : ℝ) (s : Finset (Fin k)) : ℝ :=
  ∫ x, covered r s (fun i => dist (p i) x) ∂X.measure

theorem match_centers {Xn : ℕ → PolishPointedProbability} {X : PolishPointedProbability}
    (h : SampleWeak Xn X) (p : Fin k → X) (hp : ∀ i, p i ∈ X.measure.support)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ n in atTop, ∃ q : Fin k → Xn n,
      dist (matrix (Xn n).root k q) (matrix X.root k p) < r ∧
      ∀ s, mass X p r s ≤ mass (Xn n) q r s + r := by
  let D := matrix X.root k p
  filter_upwards [match_features h (cutoffs r D) p hp hr] with n hn
  obtain ⟨q, hq⟩ := hn
  refine ⟨q, ?_, fun s => ?_⟩
  · have hn := hq none
    change |(∫ _ : Xn n, min 1 (dist (matrix (Xn n).root k q) D) ∂(Xn n).measure) -
      (∫ _ : X, min 1 (dist D D) ∂X.measure)| < r at hn
    simp only [integral_const, probReal_univ, one_smul, dist_self, min_eq_right zero_le_one,
      sub_zero] at hn
    exact (min_lt_iff.mp (abs_lt.mp hn).2).resolve_left (not_lt_of_ge hr'.le)
  · have hh := (abs_lt.mp (hq (some s))).1
    change -r < mass (Xn n) q r s - mass X p r s at hh
    linarith

end WP.V5.MeasuredGeometry.Sampling
