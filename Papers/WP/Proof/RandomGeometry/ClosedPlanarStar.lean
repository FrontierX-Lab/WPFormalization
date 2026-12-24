import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarIntegralAsymptotics
import Papers.WP.Proof.RandomGeometry.GeneralPlanarMomentDecomposition
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySaddle
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsConcentration

/-! Relative control for the actual ordered planar star count, including closed
windows of zero width. The moving type weight need not stay bounded below. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.RandomGeometry
open WP.External MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem relative_multiplier (a b c : ℕ → ℝ)
    (hc : Tendsto c atTop (𝓝 1))
    (hle : ∀ᶠ g in atTop, 0 ≤ a g ∧ b g ≤ a g ∧ a g ≤ c g * b g) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 1) ∧ ∀ᶠ g in atTop, a g = e g * b g := by
  let e := fun g => if b g = 0 then 1 else a g / b g
  have h : ∀ᶠ g in atTop, a g = e g * b g ∧ 1 ≤ e g ∧ e g ≤ max (c g) 1 := by
    filter_upwards [hle, hc.eventually (lt_mem_nhds zero_lt_one)] with g hg hcg
    have hb : 0 ≤ b g := nonneg_of_mul_nonneg_right (hg.1.trans hg.2.2) hcg
    by_cases h0 : b g = 0
    · simp only [e, ite_eq_left h0, h0, mul_zero]
      exact ⟨le_antisymm (by simpa only [h0, mul_zero] using hg.2.2) hg.1,
        le_rfl, le_max_right _ _⟩
    · have hp := lt_of_le_of_ne hb (Ne.symm h0)
      simp only [e, ite_eq_right h0]
      exact ⟨(div_mul_cancel₀ _ h0).symm, (one_le_div hp).mpr hg.2.1,
        ((div_le_iff₀ hp).mpr hg.2.2).trans (le_max_left _ _)⟩
  refine ⟨e, ?_, h.mono fun _ hg => hg.1⟩
  have ht : Tendsto (fun g => max (c g) 1) atTop (𝓝 (1 : ℝ)) := by
    simpa only [max_self] using hc.max (tendsto_const_nhds (x := (1 : ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (h.mono fun _ hg => hg.2.1) (h.mono fun _ hg => hg.2.2)

def closedPlanarWindows (r : ℕ) (q : ℝ) (lo hi : Fin r → ℝ) : Fin r → Set ℝ :=
  fun i => Icc (lo i / Real.sqrt q) (hi i / Real.sqrt q)

private theorem closed_base (P : PsiTheory) (g n r : ℕ)
    (k : Fin r → ℕ) (hk : ∀ i, 2 ≤ k i) (hkn : (∑ i, k i) ≤ n)
    (lo hi : Fin r → ℝ) (hab : ∀ i, lo i ≤ hi i) (hq : 0 < primitivePlanarEffectiveScale g n) :
    generalPlanarStarWindowBase P g n r k
      (closedPlanarWindows r (primitivePlanarEffectiveScale g n) lo hi) =
      generalPlanarStarBase P g n r k lo hi := by
  refine Eq.trans ?_ (general_planar_star_scaled_window_base_identity P g n r k hk hkn lo hi hab hq)
  unfold generalPlanarStarWindowBase
  rw [pants_window_weight_eq_product, pants_window_weight_eq_product]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact integral_Icc_eq_integral_Ioc

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)

def closedStarMean (g n r : ℕ) (k : Fin r → ℕ) (lo hi : Fin r → ℝ) : ℝ :=
  ∫ X, (generalPlanarStarWindowSum T g n r k
    (pantsWindowTest (closedPlanarWindows r (primitivePlanarEffectiveScale g n) lo hi)) X).toReal
      ∂wpProbability G g n

theorem closed_star_relative (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (r : ℕ) (k : Fin r → ℕ) (hk : ∀ i, 2 ≤ k i) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (lo hi : Fin r → ℝ) (hlo : ∀ i, 0 ≤ lo i) (hab : ∀ i, lo i ≤ hi i) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 1) ∧ ∀ᶠ g in atTop,
      closedStarMean T g (n g) r k lo hi =
        e g * generalPlanarStarWeight P r k lo hi (primitiveSaddleX g (n g)) := by
  have hn' := pants_fast_cusps_tendsto_atTop n hn
  let B := ∑ i, hi i
  have hB (i : Fin r) : hi i ≤ B :=
    Finset.single_le_sum (f := hi) (fun j _ => (hlo j).trans (hab j)) (Finset.mem_univ i)
  let L := fun g => B / Real.sqrt (primitivePlanarEffectiveScale g (n g))
  have hL : Tendsto L atTop (𝓝 0) := primitive_planar_rescaled_length_tendsto_zero n hn B
  have hC := general_planar_star_boundary_correction_tendsto P r k hk L hL
  have hcollar : 0 < 2 * Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  obtain ⟨e, he, heq⟩ := relative_multiplier
    (fun g => closedStarMean T g (n g) r k lo hi)
    (fun g => generalPlanarStarBase P g (n g) r k lo hi) _ hC (by
      filter_upwards [eventually_ge_atTop (3 : ℕ), hn'.eventually_ge_atTop ((∑ i, k i) + 2),
        (primitive_planar_scale_tendsto_atTop n hn).eventually_gt_atTop 0,
        hL.eventually (gt_mem_nhds hcollar)] with g hg hng hq hl
      let I := closedPlanarWindows r (primitivePlanarEffectiveScale g (n g)) lo hi
      have hI : ∀ i, MeasurableSet (I i) := fun _ => measurableSet_Icc
      have hs : ∀ i, I i ⊆ Icc 0 (L g) := fun i _ hx =>
        ⟨(div_nonneg (hlo i) (Real.sqrt_nonneg _)).trans hx.1,
          hx.2.trans (div_le_div_of_nonneg_right (hB i) (Real.sqrt_nonneg _))⟩
      have hf (X : G.Moduli g (n g) (fun _ => 0)) :
          generalPlanarStarWindowSum T g (n g) r k (pantsWindowTest I) X ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp : (generalPlanarWindowCount H X k (L g) I : ℝ≥0∞) ≠ ⊤)
          (generalPlanar_star_le_count H T C (by omega) X k (L g) hl I hs)
      have ha : closedStarMean T g (n g) r k lo hi =
          generalPlanarStarWindowCut P g (n g) r k I := by
        unfold closedStarMean
        rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
          (generalPlanarStarWindowSum_measurable H T MI k I hI).ennreal_toReal.aestronglyMeasurable]
        simp_rw [ENNReal.ofReal_toReal (hf _)]
        exact generalPlanarStar_windows_moment_toReal G H T MI k (by omega) hk
          (by simp only [ne_eq, Prod.mk.injEq]; omega) I hI (fun i _ hx => (hs i hx).1)
      refine ⟨integral_nonneg (fun _ => ENNReal.toReal_nonneg), ?_⟩
      rw [ha, ← closed_base P g (n g) r k hk (by omega) lo hi hab hq]
      exact general_planar_star_window_cut_bounds P g (n g) r k (by omega) (by omega)
        (by omega) hk I hI (L g) hs)
  refine ⟨fun g => e g * generalPlanarStarRelativeError P g (n g) r k, ?_, ?_⟩
  · simpa only [one_mul] using he.mul (general_planar_star_relative_error P r k n hn')
  · filter_upwards [heq, eventually_ge_atTop (1 : ℕ), hn'.eventually_ge_atTop 2] with g h hg hng
    rw [h, general_planar_star_base_identity P g (n g) r k lo hi hg hng hk, mul_assoc]

end WP.RandomGeometry
