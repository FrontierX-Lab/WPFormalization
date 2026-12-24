import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedPants.Moments

/-! Fixed physical-window pants concentration for the original count and the
same supplied WP/curve/topology family. Only actual proved moments are used. -/

noncomputable section
universe u v w z
namespace WP.V5.Stage1.FixedPants
open Set Filter MeasureTheory Task2.ShortCurves RandomGeometry WP.External
open scoped Topology BigOperators

theorem fixed_pants_concentration_proved
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (L : ℝ) (hL : 0 < L) (hcollar : L < 2*Real.arsinh 1) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun g : ℕ => (wpProbability G g (n g)).real
        {X | η ≤ |(H.pantsCount X L : ℝ) /
          (pantsScale g (n g)*pantsBoundaryMass (densityY ((n g : ℝ)/g)) L)-1|})
        atTop (𝓝 0) := by
  have hnLarge := pants_fast_cusps_tendsto_atTop n hn
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n (hnLarge.eventually_ge_atTop 1)
  have hX : ∀ᶠ g in atTop,
      MemLp (fun X : G.Moduli g (n g) (fun _ => 0) => (H.pantsCount X L : ℝ))
        2 (wpProbability G g (n g)) := by
    filter_upwards [hprob,eventually_ge_atTop (1 : ℕ)] with g hpg hg
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hpg
    exact short_pants_memLp T C hg L hcollar _ 2
  have hmean := fixed_physical_pants_factorial_moments P G H T C MI 1 (by omega)
    n hnLarge L hL hcollar
  simp only [Nat.descFactorial_one, pow_one] at hmean
  have hfactorial := fixed_physical_pants_factorial_moments P G H T C MI 2 (by omega)
    n hnLarge L hL hcollar
  simp only [cast_descFactorial_two] at hfactorial
  have hq := WP.Spectral.pantsScale_tendsto_atTop n hn
  have hscale : Tendsto (fun g : ℕ =>
      pantsScale g (n g)*pantsBoundaryMass (densityY ((n g : ℝ)/g)) L) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hq.const_mul_atTop (sq_pos_of_pos hL))
    filter_upwards [hq.eventually_ge_atTop 0] with g hg
    have hy := (Analysis.densityY_spec ((n g : ℝ)/g) (by positivity)).1
    have hh := mul_le_mul_of_nonneg_left
      (pantsBoundaryMass_lower _ L ⟨hy.1,hy.2.le⟩ hL.le) hg
    simpa only [mul_comm] using hh
  exact first_second_factorial_concentration_of_eventually
    (fun g => wpProbability G g (n g)) hprob (fun g X => (H.pantsCount X L : ℝ))
    hX (fun g => pantsScale g (n g)*pantsBoundaryMass (densityY ((n g : ℝ)/g)) L)
    hscale hmean hfactorial

end WP.V5.Stage1.FixedPants
