import Papers.WP.Proof.Spectral.FixedEnergy.DisjointWaistMoments

/-! The diagonal of the actual ordered two-waist moment in (V.3). -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Spectral.FunnelEnergyProof WP.V5.Stage1.PantsEnergy
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped ENNReal _root_.Topology

/-- The diagonal contributes only the mean of the genuine energy count.
After division by the square of the source scale its contribution
vanishes in the supercritical sublinear regime. -/
theorem sublinear_pants_waist_diagonal_zero {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (H.pantsCount X L : ℝ≥0∞) ∂wpProbability G g (n g)) /
        ENNReal.ofReal (((n g : ℝ) ^ 2 / g) ^ 2)) atTop (𝓝 0) := by
  let d (g : ℕ) : ℝ := (n g : ℝ) ^ 2 / g
  have hD : Tendsto d atTop atTop := by
    have hsq := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hfast
    apply hsq.congr'
    filter_upwards [] with g
    dsimp only [Function.comp_apply, d]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hDen := ENNReal.tendsto_ofReal_atTop.comp hD
  let μ := ∫ s in Ioc 0 L, Real.sinh (s / 2) / (8 * Real.pi ^ 2)
  have h := ENNReal.Tendsto.div (sublinear_pants_waist_mean T MI n hn hd L hL)
    (Or.inr (by simp)) hDen (Or.inr (ENNReal.ofReal_ne_top (r:=μ)))
  have hlim : ENNReal.ofReal μ / (⊤ : ℝ≥0∞) = 0 := by
    rw [div_eq_mul_inv, ENNReal.inv_top, mul_zero]
  rw [hlim] at h
  apply h.congr'
  filter_upwards [hD.eventually (eventually_ge_atTop (1 : ℝ))] with g hg
  have hpos : 0 < d g := lt_of_lt_of_le zero_lt_one hg
  change _ / ENNReal.ofReal (d g) / ENNReal.ofReal (d g) = _ / ENNReal.ofReal (d g ^ 2)
  have hinv : (ENNReal.ofReal (d g))⁻¹ * (ENNReal.ofReal (d g))⁻¹ =
      (ENNReal.ofReal (d g ^ 2))⁻¹ := by
    rw [←ENNReal.ofReal_inv_of_pos hpos, ←ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hpos),
      ←ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ←inv_pow, pow_two]
  simp only [div_eq_mul_inv, mul_assoc, hinv]

/-- The diagonal contributes negligibly to the normalized second energy moment. -/
theorem sublinear_pants_energy_diagonal_zero {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (_F : ActualFunnelFamily) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun g => (n g : ℝ) / g) atTop (𝓝 0))
    (hfast : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt (g : ℝ)) atTop atTop)
    (t : ActualOperator.LowEnergy) :
    Tendsto (fun g => (∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X t.val : ℝ≥0∞) ∂wpProbability G g (n g)) /
        ENNReal.ofReal (((n g : ℝ) ^ 2 / g) ^ 2)) atTop (𝓝 0) := by
  have hCount {g m : ℕ} (X : G.Moduli g m (fun _ => 0)) :
      (pantsEnergyCount H X t.val : ℝ≥0∞) = (H.pantsCount X (energyHomeomorph.symm t) : ℝ≥0∞) :=
    (pantsEnergyPointMeasure_count H X t).symm.trans (pantsEnergyPointMeasure_prefix H X t)
  simp_rw [hCount]
  exact sublinear_pants_waist_diagonal_zero T MI n hn hd hfast (energyHomeomorph.symm t)
    (energyHomeomorph.symm t).property

end WP.V5.Stage1.FixedEnergy
