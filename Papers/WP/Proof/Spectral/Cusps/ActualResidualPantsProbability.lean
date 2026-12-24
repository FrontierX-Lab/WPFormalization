import Papers.WP.Proof.V5.ShortCurves.Statements
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.Whole

/-! The original fixed-waist short-pants count after losing the single
constant. These events are the probabilistic inputs to Theorem 14.7. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory
open scoped Topology

universe u v w z

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.V5.Task2.ShortCurves WP.V5.Stage1.FixedPants
open WP.V5.Stage1.HTMoments WP.RandomGeometry WP.Spectral

variable (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
  (H : HyperbolicCurveGeometry.{u, v, w} G) (T : MulticurveTopology.{u, v, w, z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

set_option maxHeartbeats 4500000 in
-- The fixed-waist estimate absorbs one term in the actual probability event.
include T C MI in
/-- The exact fixed-waist event used in (14.17), with the single
constant already subtracted from the count. -/
theorem fixed_pants_minus_one_probability
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (L : ℝ) (hL : 0 < L) (hShort : L < 2 * Real.arsinh 1) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | WP.pantsScale g (n g) * L ^ 2 / 4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ)})
      atTop (𝓝 1) := by
  let q (g : ℕ) := WP.pantsScale g (n g)
  let m (g : ℕ) := q g * pantsBoundaryMass (WP.densityY ((n g : ℝ) / g)) L
  let A (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | q g * L ^ 2 / 4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ)}
  let B (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | (1/2:ℝ) ≤ |(H.pantsCount X L : ℝ) / m g - 1|}
  have hProb := wpProbability_eventually_probability P G n
    ((fast_cusps_eventually_two n hn).mono fun _ h => by omega)
  have hB : Tendsto (fun g => (wpProbability G g (n g)).real (B g)) atTop (𝓝 0) :=
    fixed_pants_concentration P G H T C MI n hn L hL hShort (1/2) (by norm_num)
  have hMap : Measurable (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) := measurable_of_countable _
  have hMeas (g : ℕ) : MeasurableSet (A g) :=
    measurableSet_le measurable_const (hMap.comp (H.measurable_pantsCount L))
  apply probability_one_of_bad_event _ hProb A B hMeas hB
  have hq := (WP.Spectral.pantsScale_tendsto_atTop n hn).const_mul_atTop (sq_pos_of_pos hL)
  filter_upwards [hq.eventually_ge_atTop (4:ℝ)] with g hqg
  have hScale : 4 ≤ q g * L^2 := by simpa only [q,mul_comm] using hqg
  have hq0 : 0 < q g := by
    by_contra! hb
    linarith [mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg L)]
  have hy := (WP.Analysis.densityY_spec ((n g : ℝ) / g) (by positivity)).1
  have hm : q g * L^2 ≤ m g :=
    mul_le_mul_of_nonneg_left (pantsBoundaryMass_lower _ L ⟨hy.1,hy.2.le⟩ hL.le) hq0.le
  have hm0 : 0 < m g := (by norm_num : (0:ℝ) < 4).trans_le (hScale.trans hm)
  intro X hX
  have hX' : |(H.pantsCount X L : ℝ) / m g - 1| < 1/2 := lt_of_not_ge hX
  have hPants : m g / 2 < (H.pantsCount X L : ℝ) := by
    have h := (lt_div_iff₀ hm0).mp
      (show (1/2:ℝ) < (H.pantsCount X L : ℝ)/m g by linarith [(abs_lt.mp hX').1])
    linarith
  have hN : 1 ≤ H.pantsCount X L := by
    by_contra! hN
    have hZero : H.pantsCount X L = 0 := by omega
    rw [hZero,Nat.cast_zero] at hPants
    linarith
  change q g * L^2 / 4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ)
  rw [Nat.cast_sub hN,Nat.cast_one]
  linarith

set_option maxHeartbeats 4500000 in
-- The fixed-genus count uses the same positive coefficient after the unit loss.
include C MI in
/-- At fixed genus the actual planar-side count has the same positive
coefficient uniformly in the genus, with the loss of one absorbed. -/
theorem fixed_genus_pants_minus_one_probability
    (RG : MulticurveRestrictionGeometry G H T) (L : ℝ) (hL : 0 < L)
    (hShort : L < 2 * Real.arsinh 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℕ,
      Tendsto (fun n => (wpProbability G g n).real
        {X | c * n ≤ ((planarCuspCount T X 2 L - 1 : ℕ) : ℝ)}) atTop (𝓝 1) := by
  obtain ⟨c,hc,hPrior⟩ := faithful_ht_fixed_genus_pants P G H T RG C MI L hL hShort
  refine ⟨c/2,half_pos hc,fun g => ?_⟩
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ).const_mul_atTop hc).eventually_ge_atTop (2:ℝ)
  have hp : ∀ᶠ n in atTop, IsProbabilityMeasure (wpProbability G g n) := by
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n h
    exact WP.V5.CoefficientsVolume.actual_wp_probability P G g n
      (by unfold WP.Stable; omega) (by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hPrior g) tendsto_const_nhds ?_ ?_
  · filter_upwards [hn,hp] with n hn hp
    let : IsProbabilityMeasure (wpProbability G g n) := hp
    refine measureReal_mono ?_ (by finiteness)
    intro X hX
    change c * n ≤ (planarCuspCount T X 2 L : ℝ) at hX
    have hN : 1 ≤ planarCuspCount T X 2 L := by
      by_contra! hN
      have hZ : planarCuspCount T X 2 L = 0 := by omega
      rw [hZ,Nat.cast_zero] at hX
      linarith
    change (c/2) * n ≤ ((planarCuspCount T X 2 L - 1 : ℕ) : ℝ)
    rw [Nat.cast_sub hN,Nat.cast_one]
    linarith
  · filter_upwards [hp] with n hp
    let : IsProbabilityMeasure (wpProbability G g n) := hp
    simpa only [probReal_univ] using (measureReal_mono (subset_univ _) (by finiteness :
      wpProbability G g n univ ≠ ⊤) : (wpProbability G g n).real _ ≤ _)

end WP.V5.Spectral.ShortPantsResidual
