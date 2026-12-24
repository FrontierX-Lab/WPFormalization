import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLocalStar

/-! Count mesh positions close in radius to the independent mark, uniformly
over all choices of a central geodesic. No probability estimate on any
individual geodesic is needed for these positions. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

def offset (q : Observation) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * q.1.2 (0, q.2) / depth q.1.1.2

def nearLevel (n i : ℕ) (L : ℝ) : Set Observation :=
  {q | |offset q n - ((i : ℝ) + 1)| ≤ L}

theorem measurableSet_nearLevel (n i : ℕ) (L : ℝ) : MeasurableSet (nearLevel n i L) := by
  have hd : Continuous depth := by
    have h := pathNegativeMinimum_lipschitz.continuous
    unfold depth
    fun_prop
  unfold nearLevel offset
  apply measurableSet_le _ measurable_const
  exact ((measurable_const.mul
    (show Continuous (fun q : Observation => q.1.2 (0, q.2)) by fun_prop).measurable).div
      (hd.measurable.comp measurable_fst.fst.snd) |>.sub measurable_const).abs

private theorem level_card (F : Finset ℕ) (b L : ℝ) (hL : 0 ≤ L)
    (h : ∀ i ∈ F, |b - ((i : ℝ) + 1)| ≤ L) : (F.card : ℝ) ≤ 2 * L + 1 := by
  by_cases hn : F.Nonempty
  · let a := F.min' hn
    let c := F.max' hn
    have ha : a ∈ F := F.min'_mem hn
    have hc : c ∈ F := F.max'_mem hn
    have hF : F ⊆ Finset.Icc a c :=
      fun i hi => Finset.mem_Icc.mpr ⟨F.min'_le i hi, F.le_max' i hi⟩
    have hca : a ≤ c := F.min'_le c hc
    have he := Finset.card_le_card hF
    rw [Nat.card_Icc] at he
    have hj : (F.card : ℝ) + a ≤ c + 1 := by
      exact_mod_cast (show F.card + a ≤ c + 1 by omega)
    linarith only [hj, (abs_le.mp (h a ha)).2, (abs_le.mp (h c hc)).1]
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero]
  positivity

theorem nearLevel_mass (μ : Measure Observation) [IsProbabilityMeasure μ] (n : ℕ) {L : ℝ}
    (hL : 0 ≤ L) :
    (∑ i ∈ Finset.range n, μ.real (nearLevel n i L)) ≤ 2 * L + 1 := by
  classical
  let f (i : ℕ) := (nearLevel n i L).indicator (fun _ => (1 : ℝ))
  have hf (i : ℕ) : Integrable (f i) μ :=
    (integrable_const _).indicator (measurableSet_nearLevel _ _ _)
  have h (q : Observation) : (∑ i ∈ Finset.range n, f i q) ≤ 2 * L + 1 := by
    let F := (Finset.range n).filter fun i => q ∈ nearLevel n i L
    have he : (∑ i ∈ Finset.range n, f i q) = (F.card : ℝ) := by
      unfold F f
      simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [he]
    exact level_card F (offset q n) L hL fun i hi => (Finset.mem_filter.mp hi).2
  have ht := integral_mono (integrable_finsetSum _ (fun i _ => hf i))
    (integrable_const (2 * L + 1)) (show (fun q => ∑ i ∈ Finset.range n, f i q) ≤
      fun _ => 2 * L + 1 from h)
  rw [integral_finsetSum _ (fun i _ => hf i), integral_const, probReal_univ, one_smul] at ht
  simpa only [f, integral_indicator (measurableSet_nearLevel _ _ _), setIntegral_const,
    smul_eq_mul, mul_one] using ht

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
