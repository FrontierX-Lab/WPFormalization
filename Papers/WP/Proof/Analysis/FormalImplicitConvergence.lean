import Papers.WP.Proof.Analysis.FormalAnalyticInverse
import Papers.WP.Proof.Analysis.FormalAnalyticSubstitution

/-!
# Convergence of the general formal implicit solution

A genuine analytic branch is constructed from the coefficient Jacobian.
Its Taylor series satisfies the original finite formal equations, and formal
uniqueness identifies any given zero-constant solution with this convergent
Taylor series. All real signs and arbitrary invertible Jacobians are retained.
-/

noncomputable section
namespace WP.Analysis
open scoped BigOperators Topology NNReal ENNReal
set_option maxHeartbeats 1200000

/-- The original general signed formal implicit function theorem, without any
positivity or triangularity restriction. -/
theorem convergent_formal_implicit_solution_proved (m : ℕ)
    (Φ : Fin m → MvPowerSeries (Option (Fin m)) ℝ)
    (hzero : ∀ i, MvPowerSeries.coeff 0 (Φ i) = 0)
    (hconv : ∃ r : ℝ, 0 < r ∧ ∀ i,
      Summable (fun α => |MvPowerSeries.coeff α (Φ i)| * r ^ multiDegree α))
    (hjacobian : Matrix.det ((1 : Matrix (Fin m) (Fin m) ℝ) -
      Matrix.of (fun i l => MvPowerSeries.coeff (Finsupp.single (some l) 1) (Φ i))) ≠ 0)
    (U : Fin m → PowerSeries ℝ)
    (hUzero : ∀ i, PowerSeries.coeff 0 (U i) = 0)
    (hfixed : ∀ i j, PowerSeries.coeff j (U i) = substitutionCoeff (Φ i) U j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i,
      Summable (fun j => |PowerSeries.coeff j (U i)| * ρ ^ j) := by
  obtain ⟨z, hz, hz0, hzeq⟩ := exists_analytic_implicit_branch Φ hzero hconv hjacobian
  obtain ⟨r, hr, hΦ⟩ := hconv
  let V : Fin m → PowerSeries ℝ := fun i => scalarTaylor (fun t => z t (some i))
  have hVzero (i : Fin m) : PowerSeries.coeff 0 (V i) = 0 := by
    simp [V, hz0]
  have hVfixed (i : Fin m) (j : ℕ) : PowerSeries.coeff j (V i) = substitutionCoeff (Φ i) V j := by
    have heq : (fun t => z t (some i)) =ᶠ[nhds 0]
        (fun t => (formalMultilinearOfMv (Φ i)).sum (z t)) := hzeq.mono (fun t ht => ht.2 i)
    change PowerSeries.coeff j (scalarTaylor (fun t => z t (some i))) = _
    rw [scalarTaylor_congr heq]
    exact scalarTaylor_substitutionCoeff (Φ i) r hr (hΦ i) z hz hz0
      (hzeq.mono (fun t ht => ht.1)) j
  have hUV := formal_implicit_unique Φ hjacobian U V hUzero hVzero hfixed hVfixed
  rw [hUV]
  apply finite_family_common_radius
  intro i
  exact scalarTaylor_summable
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Option (Fin m) => ℝ)
      (some i)).analyticAt (z 0)).comp hz)

end WP.Analysis
