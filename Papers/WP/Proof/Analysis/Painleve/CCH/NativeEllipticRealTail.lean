import Papers.WP.Proof.Analysis.Painleve.CCH.NativeEnergyCurvePoints
import Papers.WP.Proof.Analysis.Painleve.CCH.NativeEnergyTail

/-! Genuine nondegenerate fibers on the actual canonical positive real tail.
Avoidance of both bad energy values is proved from the actual scaled energy
limit, rather than assumed as a seed or encoded in an abstract curve field. -/
noncomputable section
namespace WP.Analysis.PainleveNativeElliptic
open Complex Filter Set PainleveNativeEnergy PainleveBorel PainleveNativeAsymptotic
open WP.External.PainleveAnalytic
open scoped Topology

theorem actualNativeEnergy_discriminant_scaled_limit (side : Side) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ 8 *
      (nativeWeierstrass (actualNativeEnergy side (t : ℂ))).Δ) atTop
      (𝓝 (5184 * (392 / 625 : ℂ) ^ 2)) := by
  have hs := actualNativeEnergy_real_scaled_limit side
  have hz : Tendsto (fun t : ℝ => actualNativeEnergy side (t : ℂ)) atTop (𝓝 0) :=
    nativeSmall_energy_real_limit side _ (actualNativeSolution_nativeSmall side)
  have hh := ((hs.mul ((hz.const_mul 3).add_const 4)).const_mul (-1296))
  convert hh using 1
  · funext t
    rw [nativeWeierstrass_discriminant]
    ring
  · norm_num

/-- Same actual canonical jet, same fiber, with a genuine threshold chosen
from the proved limit. The discriminant approaches zero, so no uniform
positive discriminant bound is asserted. -/
theorem actualNativeEnergy_elliptic_real_tail (side : Side) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t →
      AnalyticAt ℂ (actualNativeSolution side) (t : ℂ) ∧
      actualNativeEnergy side (t : ℂ) ≠ 0 ∧
      actualNativeEnergy side (t : ℂ) ≠ -4 / 3 ∧
      (nativeWeierstrass (actualNativeEnergy side (t : ℂ))).IsElliptic ∧
      (nativeWeierstrass (actualNativeEnergy side (t : ℂ))).toAffine.Nonsingular
        (actualNativeSolution side (t : ℂ)) (((Real.sqrt 3 : ℝ) : ℂ) *
          deriv (actualNativeSolution side) (t : ℂ)) := by
  have hd : ∀ᶠ t : ℝ in atTop,
      (nativeWeierstrass (actualNativeEnergy side (t : ℂ))).Δ ≠ 0 := by
    have hn : (5184 * (392 / 625 : ℂ) ^ 2) ≠ 0 := by norm_num
    have he := (actualNativeEnergy_discriminant_scaled_limit side).eventually
      (eventually_ne_nhds hn)
    filter_upwards [he] with t ht hz
    exact ht (by rw [hz, mul_zero])
  obtain ⟨R,hR⟩ := eventually_atTop.mp hd
  obtain ⟨S,_hS,ha⟩ := nativeSmall_cone_data side (actualNativeSolution side)
    (actualNativeSolution_nativeSmall side) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max (max R S) 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro t ht
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hR' : R ≤ t := (le_max_left R S).trans ((le_max_left _ _).trans ht)
  have hS' : S ≤ t := (le_max_right R S).trans ((le_max_left _ _).trans ht)
  have han : AnalyticAt ℂ (actualNativeSolution side) (t : ℂ) := by
    apply (ha (t : ℂ) (by simpa only [Complex.norm_of_nonneg ht0] using hS') ?_).1
    simp only [Complex.norm_of_nonneg ht0, Complex.ofReal_re]
    linarith
  have hΔ := hR t hR'
  have hb := (nativeWeierstrass_discriminant_ne_zero_iff _).mp hΔ
  exact ⟨han,hb.1,hb.2,(nativeWeierstrass_elliptic_iff _).mpr hb,
    nativeEnergy_curve_nonsingular _ _ hΔ⟩

end WP.Analysis.PainleveNativeElliptic
