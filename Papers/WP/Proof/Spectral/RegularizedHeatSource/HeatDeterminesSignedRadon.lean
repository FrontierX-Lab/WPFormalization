import Papers.WP.Proof.Spectral.RegularizedHeatSource.WeightedHeatApproximation
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.WeightedDual
import Papers.WP.Proof.Probability.SignedRadonPairingExt

/-! Uniqueness in the heat characterization (19.12), on the same signed
Radon carrier as (19.11). Heat values on an arithmetic progression suffice. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory WP.Probability
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.ResidualVariation
open scoped _root_.Topology NNReal CompactlySupported Polynomial

/-- The exponentially weighted finite polynomials separate locally finite
signed Radon measures whenever the relevant heat integrals exist. -/
theorem signed_radon_eq_of_arithmetic_heat_moments
    (p q : RadonDifferencePair ℝ≥0) (t : ℝ)
    (hp : ∀ k : ℕ, Integrable (fun x : ℝ≥0 => Real.exp (-(t+(k:ℝ))*(x:ℝ))) p.1.toMeasure ∧
      Integrable (fun x : ℝ≥0 => Real.exp (-(t+(k:ℝ))*(x:ℝ))) p.2.toMeasure)
    (hq : ∀ k : ℕ, Integrable (fun x : ℝ≥0 => Real.exp (-(t+(k:ℝ))*(x:ℝ))) q.1.toMeasure ∧
      Integrable (fun x : ℝ≥0 => Real.exp (-(t+(k:ℝ))*(x:ℝ))) q.2.toMeasure)
    (hEq : ∀ k : ℕ,
      ((∫ x : ℝ≥0, Real.exp (-(t+(k:ℝ))*(x:ℝ)) ∂p.1.toMeasure)-
        (∫ x : ℝ≥0, Real.exp (-(t+(k:ℝ))*(x:ℝ)) ∂p.2.toMeasure)) =
      ((∫ x : ℝ≥0, Real.exp (-(t+(k:ℝ))*(x:ℝ)) ∂q.1.toMeasure)-
        (∫ x : ℝ≥0, Real.exp (-(t+(k:ℝ))*(x:ℝ)) ∂q.2.toMeasure))) :
    LocallyFiniteSignedRadonMeasure.ofDifference _ p = LocallyFiniteSignedRadonMeasure.ofDifference _ q := by
  apply LocallyFiniteSignedRadonMeasure.pairing_ext
  intro F
  change radonDifferencePairing _ p F = radonDifferencePairing _ q F
  let w (k : ℕ) (x : ℝ≥0) := Real.exp (-(t+(k:ℝ))*(x:ℝ))
  let L (m : RadonDifferencePair ℝ≥0) := (∫ x, w 0 x ∂m.1.toMeasure)+(∫ x, w 0 x ∂m.2.toMeasure)
  have hL (m : RadonDifferencePair ℝ≥0) : 0≤L m :=
    add_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) (integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hLtot : 0 ≤ L p+L q := add_nonneg (hL _) (hL _)
  by_contra H
  let D := |radonDifferencePairing _ p F-radonDifferencePairing _ q F|
  have hD : 0<D := abs_pos.mpr (sub_ne_zero.mpr H)
  let ε := D/(2*(L p+L q+1))
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨P,hP⟩ := compact_energy_heat_weighted_polynomial F t ε hε
  let V (x : ℝ≥0) := Real.exp (-t*(x:ℝ))*P.eval (Real.exp (-(x:ℝ)))
  have hV : V = fun x => ∑ k ∈ P.support, P.coeff k*w k x := by
    funext x
    unfold V w
    rw [Polynomial.eval_eq_sum,Polynomial.sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [←Real.exp_nat_mul,show -(t+(k:ℝ))*(x:ℝ) = -t*(x:ℝ)+(k:ℝ)*(-(x:ℝ)) by ring,Real.exp_add]
    ring
  have hInt (m : Measure ℝ≥0) (hm : ∀ k, Integrable (w k) m) : Integrable V m := by
    rw [hV]
    exact integrable_finsetSum _ (fun k _ => (hm k).const_mul _)
  have hI (m : Measure ℝ≥0) (hm : ∀ k, Integrable (w k) m) :
      (∫ x, V x ∂m) = ∑ k ∈ P.support, P.coeff k*(∫ x, w k x ∂m) := by
    change integral m V = _
    rw [hV,integral_finsetSum _ (fun k _ => (hm k).const_mul _)]
    exact Finset.sum_congr rfl (fun k _ => integral_const_mul _ _)
  let G (m : RadonDifferencePair ℝ≥0) := (∫ x, V x ∂m.1.toMeasure)-(∫ x, V x ∂m.2.toMeasure)
  have hG : G p=G q := by
    dsimp only [G]
    rw [hI _ (fun k => (hp k).1),hI _ (fun k => (hp k).2),hI _ (fun k => (hq k).1),hI _ (fun k => (hq k).2)]
    simp only [←Finset.sum_sub_distrib,←mul_sub]
    exact Finset.sum_congr rfl (fun k _ => congrArg (P.coeff k * ·) (hEq k))
  have hOne (m : LocallyFiniteRadonMeasure ℝ≥0) (hm : ∀ k, Integrable (w k) m.toMeasure) :
      |(∫ x, F x ∂m.toMeasure)-(∫ x, V x ∂m.toMeasure)| ≤ ε*(∫ x, w 0 x ∂m.toMeasure) := by
    have hi : Integrable (fun x => F x) m.toMeasure := F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
    have hh := norm_integral_le_of_norm_le (f:=fun x => F x-V x) ((hm 0).const_mul ε)
      (ae_of_all _ (fun x => by simpa [w,V,Real.norm_eq_abs] using hP x))
    rw [integral_sub hi (hInt _ hm),integral_const_mul,Real.norm_eq_abs] at hh
    exact hh
  have hPair (m : RadonDifferencePair ℝ≥0)
      (hm : ∀ k, Integrable (w k) m.1.toMeasure ∧ Integrable (w k) m.2.toMeasure) :
      |radonDifferencePairing _ m F-G m| ≤ ε*L m := by
    have h₁ := hOne m.1 (fun k => (hm k).1)
    have h₂ := hOne m.2 (fun k => (hm k).2)
    change |((∫ x, F x ∂m.1.toMeasure)-(∫ x, F x ∂m.2.toMeasure))-
      ((∫ x,V x ∂m.1.toMeasure)-(∫ x,V x ∂m.2.toMeasure))| ≤ _
    rw [show ((∫ x,F x ∂m.1.toMeasure)-(∫ x,F x ∂m.2.toMeasure))-
      ((∫ x,V x ∂m.1.toMeasure)-(∫ x,V x ∂m.2.toMeasure)) =
      ((∫ x,F x ∂m.1.toMeasure)-(∫ x,V x ∂m.1.toMeasure))-
      ((∫ x,F x ∂m.2.toMeasure)-(∫ x,V x ∂m.2.toMeasure)) by ring]
    exact (abs_sub _ _).trans (by unfold L; rw [mul_add]; exact add_le_add h₁ h₂)
  have hContr : D ≤ ε*(L p+L q) := by
    unfold D
    rw [show radonDifferencePairing ℝ≥0 p F-radonDifferencePairing ℝ≥0 q F =
      (radonDifferencePairing ℝ≥0 p F-G p)-(radonDifferencePairing ℝ≥0 q F-G q) by rw [hG]; ring]
    exact (abs_sub _ _).trans (by rw [mul_add]; exact add_le_add (hPair p hp) (hPair q hq))
  have hLt : ε*(L p+L q)<D := by
    unfold ε
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0<2*(L p+L q+1))).mpr
    nlinarith [mul_nonneg hD.le hLtot]
  exact (not_lt_of_ge hContr) hLt

/-- Hence the representation in (19.12) is unique from its complex heat
transform alone. No convergence or comparison with compact tests is assumed. -/
theorem signed_radon_eq_of_heat_transform (p q : RadonDifferencePair ℝ≥0)
    (hp : ∀ z : ℂ, 0<z.re → Integrable (fun x : ℝ≥0 => heatTest z x) p.1.toMeasure ∧
      Integrable (fun x : ℝ≥0 => heatTest z x) p.2.toMeasure)
    (hq : ∀ z : ℂ, 0<z.re → Integrable (fun x : ℝ≥0 => heatTest z x) q.1.toMeasure ∧
      Integrable (fun x : ℝ≥0 => heatTest z x) q.2.toMeasure)
    (hEq : ∀ z : ℂ, 0<z.re →
      ((∫ x : ℝ≥0, heatTest z x ∂p.1.toMeasure)-(∫ x : ℝ≥0, heatTest z x ∂p.2.toMeasure)) =
      ((∫ x : ℝ≥0, heatTest z x ∂q.1.toMeasure)-(∫ x : ℝ≥0, heatTest z x ∂q.2.toMeasure))) :
    LocallyFiniteSignedRadonMeasure.ofDifference _ p = LocallyFiniteSignedRadonMeasure.ofDifference _ q := by
  have hI (m : RadonDifferencePair ℝ≥0)
      (hm : ∀ z : ℂ, 0<z.re → Integrable (fun x : ℝ≥0 => heatTest z x) m.1.toMeasure ∧
        Integrable (fun x : ℝ≥0 => heatTest z x) m.2.toMeasure) (k : ℕ) :
      Integrable (fun x : ℝ≥0 => Real.exp (-(1+(k:ℝ))*(x:ℝ))) m.1.toMeasure ∧
        Integrable (fun x : ℝ≥0 => Real.exp (-(1+(k:ℝ))*(x:ℝ))) m.2.toMeasure := by
    have hk : 0 < (((1+(k:ℝ)):ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
    use (by simpa only [heatTest_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using (hm _ hk).1.norm)
    simpa only [heatTest_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using (hm _ hk).2.norm
  apply signed_radon_eq_of_arithmetic_heat_moments p q 1 (hI p hp) (hI q hq)
  intro k
  have hk : 0 < (((1+(k:ℝ)):ℝ):ℂ).re := by rw [Complex.ofReal_re]; positivity
  simpa only [heatTest_ofReal,integral_complex_ofReal,Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re (hEq _ hk)

end WP.V5.Stage1.RegularizedHeat
