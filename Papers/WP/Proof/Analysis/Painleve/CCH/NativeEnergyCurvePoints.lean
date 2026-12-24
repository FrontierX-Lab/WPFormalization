import Papers.WP.Proof.Analysis.Painleve.CCH.NativeWeierstrassFamily
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeEnergyLocalFlow

/-! Actual energy jets and their genuine inverse-coordinate flow lie on the
same computed Weierstrass family. No abstract elliptic model is substituted. -/
noncomputable section
namespace WP.Analysis.PainleveNativeElliptic
open Complex Filter PainleveNativeEnergy PainleveBorel
open WP.External.PainleveAnalytic
open scoped Topology

theorem nativeEnergy_curve_point (h : ℂ → ℂ) (x : ℂ) :
    (nativeWeierstrass (nativeEnergy h x)).toAffine.Equation (h x)
      (((Real.sqrt 3 : ℝ) : ℂ) * deriv h x) := by
  apply (nativeWeierstrass_equation_iff _ _ _).mpr
  exact nativeEnergy_curve h x

/-- A nonzero actual velocity gives a nonsingular actual affine point, even
when one does not assume global nondegeneracy of the fiber. -/
theorem nativeEnergy_curve_nonsingular_of_velocity (h : ℂ → ℂ) (x : ℂ)
    (hv : deriv h x ≠ 0) :
    (nativeWeierstrass (nativeEnergy h x)).toAffine.Nonsingular (h x)
      (((Real.sqrt 3 : ℝ) : ℂ) * deriv h x) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨nativeEnergy_curve_point h x, Or.inr ?_⟩
  simp only [nativeWeierstrass, zero_mul, add_zero]
  exact mul_ne_zero (by norm_num) (mul_ne_zero native_vertical_scale_ne_zero hv)

theorem nativeEnergy_curve_nonsingular (h : ℂ → ℂ) (x : ℂ)
    (hΔ : (nativeWeierstrass (nativeEnergy h x)).Δ ≠ 0) :
    (nativeWeierstrass (nativeEnergy h x)).toAffine.Nonsingular (h x)
      (((Real.sqrt 3 : ℝ) : ℂ) * deriv h x) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    (nativeEnergy_curve_point h x)

theorem actualNativeEnergy_curve_point (side : Side) (x : ℂ) :
    (nativeWeierstrass (actualNativeEnergy side x)).toAffine.Equation
      (actualNativeSolution side x) (((Real.sqrt 3 : ℝ) : ℂ) *
        deriv (actualNativeSolution side) x) :=
  nativeEnergy_curve_point _ _

/-- The actual local energy flow gives points on these same fibers, not
points on an independently chosen curve or a separately existing model. -/
theorem actualNativeEnergy_local_curve_flow (side : Side) (x : ℂ)
    (hx : x / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (ha : AnalyticAt ℂ (actualNativeSolution side) x)
    (hv : deriv (actualNativeSolution side) x ≠ 0) :
    let h := actualNativeSolution side
    let X := nativeLocalTime h x ha hv
    ∀ᶠ u in 𝓝 (h x),
      (nativeWeierstrass (actualNativeEnergy side (X u))).toAffine.Nonsingular u
        (((Real.sqrt 3 : ℝ) : ℂ) * deriv h (X u)) ∧
      HasDerivAt X (deriv h (X u))⁻¹ u ∧
      HasDerivAt (fun v => actualNativeEnergy side (X v))
        (-2 * (deriv h (X u) / X u - (392 / 625 : ℂ) / (X u) ^ 4)) u := by
  let h := actualNativeSolution side
  let X := nativeLocalTime h x ha hv
  have hf := (actualNativeEnergy_local_flow side x hx ha hv).2.2
  filter_upwards [hf, nativeLocalTime_flow h x ha hv] with u hu hvu
  rcases hu with ⟨hval,hXu,hEu,_hc⟩
  refine ⟨?_,hXu,hEu⟩
  have hp := nativeEnergy_curve_nonsingular_of_velocity h (X u) hvu.2.2.1
  have hval' : h (X u) = u := hval
  rw [hval'] at hp
  exact hp

end WP.Analysis.PainleveNativeElliptic
