import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.Measurable
import Papers.WP.Proof.Critical.SupercriticalEndpointLargeRank.Scale

/-! The large-rank part of the author-revised Appendix Q.1. A genuine
common boundary of high rank forces many short nonseparating curves.
The bound applies to the event, rather than to a multicurve moment. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.EndpointLargeRank
open WP WP.External WP.Critical WP.RandomGeometry
open WP.V5.CompetingCuts WP.V5.CommonBoundary WP.V5.DenseGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- This is the high-rank event in the source cut split, with all cusp
allocations and both side genera. The same orbit measurability input as
in the full common-boundary event suffices. -/
theorem large_twoSide_event_measurable (MI : MirzakhaniIntegration G H T)
    (g n : ℕ) (M u : ℝ) : MeasurableSet (largeTwoSideEvent T g n M u) := by
  have he : largeTwoSideEvent T g n M u =
      ⋃ r : ℕ, ⋃ o : {o : T.Orbit g n r // TwoSide (T.cut o)},
        {X | 2 ≤ r ∧ (g : ℝ) / 2 < r ∧
          ∃ f : Fin r → H.Primitive g n X, T.orbitMem o.val X f ∧
            (∑ i, H.length (f i)) ≤ Real.pi * (M + 2) * u * (g : ℝ)} := by
    ext X
    simp only [largeTwoSideEvent, mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · rintro ⟨r, hr, hg, o, ho, hX⟩
      exact ⟨r, o, ho, hr, hg, hX⟩
    · rintro ⟨r, o, ho, hr, hg, hX⟩
      exact ⟨r, hr, hg, o, ho, hX⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro r
  apply MeasurableSet.iUnion
  intro o
  by_cases hr : 2 ≤ r ∧ (g : ℝ) / 2 < r
  · simpa only [hr.1, hr.2, true_and] using
      orbit_length_exists_measurable T MI o.val (Real.pi * (M + 2) * u * (g : ℝ))
  · have hempty : {X | 2 ≤ r ∧ (g : ℝ) / 2 < r ∧
        ∃ f : Fin r → H.Primitive g n X, T.orbitMem o.val X f ∧
          (∑ i, H.length (f i)) ≤ Real.pi * (M + 2) * u * (g : ℝ)} = ∅ := by
      ext X
      exact ⟨fun hx => (hr ⟨hx.1, hx.2.1⟩).elim, fun hx => hx.elim⟩
    rw [hempty]
    exact MeasurableSet.empty

/-- Every actual high-rank common boundary in the revised Q.1 cut split
has probability at most C u²/(g ε^(3/2)), with ε the actual saddle deficit.
The bound is uniform above fixed genus and density thresholds. -/
theorem endpoint_large_rank_probability (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g n : ℕ, g₀ ≤ g → M ≤ (n : ℝ) / g →
        ∀ u ∈ Ioc (0 : ℝ) (denseEpsilon g n),
          wpProbability G g n (largeTwoSideEvent T g n ((n : ℝ) / g) u) ≤
            ENNReal.ofReal (C * u ^ 2 /
              ((g : ℝ) * Real.rpow (denseEpsilon g n) (3 / 2 : ℝ))) := by
  obtain ⟨C₀, M, hC₀, hM, g₀, hg₀, hScales⟩ := endpoint_large_rank_scales P
  let A : ℝ := 28 * Real.pi
  let C : ℝ := 2 * Real.exp A * C₀ * A ^ 2
  refine ⟨C, M, by dsimp [C, A]; positivity, hM, g₀, hg₀, ?_⟩
  intro g n hg hn u hu
  let ε := denseEpsilon g n
  obtain ⟨hε, hε₁, hScale, hParent, hRatio⟩ := hScales g n hg hn
  change 0 < ε at hε
  change ε ≤ 1 at hε₁
  change (n : ℝ) * ε ≤ 5 * (g : ℝ) at hScale
  change volumeModel P (g - 1) (n + 2) / volumeModel P g n ≤ C₀ * Real.sqrt ε at hRatio
  have hg₃ : 3 ≤ g := hg₀.trans hg
  have hgp : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hu0 : 0 ≤ u := hu.1.le
  let L : ℝ := A * u / ε
  have hL : 0 < L := div_pos (mul_pos hA hu.1) hε
  have hLA : L ≤ A :=
    (div_le_iff₀ hε).mpr (mul_le_mul_of_nonneg_left hu.2 hA.le)
  let M' : ℝ := 7 / ε - 2
  have hM'Eq : M' + 2 = 7 / ε := by dsimp [M']; ring
  have hM' : 0 < M' := by
    have ht : 2 < 7 / ε := (lt_div_iff₀ hε).mpr (by linarith)
    dsimp [M']
    linarith
  have hDensity : (n : ℝ) / g + 2 ≤ M' + 2 := by
    rw [hM'Eq]
    apply (le_div_iff₀ hε).mpr
    have hs : (n : ℝ) / g * ε ≤ 5 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hgp).mpr hScale
    nlinarith
  have hWindow : 4 * Real.pi * (M' + 2) * u = L := by
    rw [hM'Eq]
    dsimp [L, A]
    ring
  let μ := wpProbability G g n
  let F : G.Moduli g n (fun _ => 0) → ℝ≥0∞ := fun X => primitiveNonseparatingWindowSum T X L
  have hMean : (∫⁻ X, F X ∂μ) ≤ ENNReal.ofReal
      (Real.exp L * (C₀ * Real.sqrt ε) * (L ^ 2 / 2)) := by
    apply (primitiveNonseparating_probability_lintegral_upper T MI (g := g) (n := n)
      hg₃ L hL.le hParent).trans
    exact ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRatio (Real.exp_pos _).le) (by positivity)
  have hF : AEMeasurable F μ := (primitiveNonseparatingWindowSum_measurable T MI L).aemeasurable
  have hThreshold : ENNReal.ofReal (4 / (g : ℝ)) * ENNReal.ofReal ((g : ℝ) / 4) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h : 4 / (g : ℝ) * ((g : ℝ) / 4) = 1 := by field_simp
    rw [h, ENNReal.ofReal_one]
  have hEvent : μ (largeTwoSideEvent T g n ((n : ℝ) / g) u) ≤
      ∫⁻ X, ENNReal.ofReal (4 / (g : ℝ)) * F X ∂μ := by
    apply meas_le_lintegral₀ (measurable_const.aemeasurable.mul hF)
    intro X hX
    obtain ⟨r, hr, hrank, o, hTwo, f, hf, hLen⟩ := hX
    have hLen' : (∑ i, H.length (f i)) ≤ Real.pi * (M' + 2) * u * (g : ℝ) := by
      apply hLen.trans
      gcongr
    have hCount := large_twoSide_nonseparating_count T RG M' u hM' hu.1 hr hrank o hTwo X f hf hLen'
    rw [hWindow] at hCount
    rw [← hThreshold]
    exact mul_le_mul' le_rfl hCount
  have hεPow : Real.rpow ε (3 / 2 : ℝ) = (Real.sqrt ε) ^ 3 := by
    rw [Real.sqrt_eq_rpow]
    convert (Real.rpow_mul_natCast hε.le (1 / 2 : ℝ) 3) using 2 <;> norm_num
  have hRoot : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  calc
    _ ≤ _ := hEvent
    _ = ENNReal.ofReal (4 / (g : ℝ)) * (∫⁻ X, F X ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (4 / (g : ℝ)) * ENNReal.ofReal
        (Real.exp L * (C₀ * Real.sqrt ε) * (L ^ 2 / 2)) := mul_le_mul' le_rfl hMean
    _ = ENNReal.ofReal (4 / (g : ℝ) *
        (Real.exp L * (C₀ * Real.sqrt ε) * (L ^ 2 / 2))) :=
      (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (4 / (g : ℝ) *
        (Real.exp A * (C₀ * Real.sqrt ε) * (L ^ 2 / 2))) := by
      apply ENNReal.ofReal_le_ofReal
      gcongr
    _ = _ := by
      congr 1
      change _ = C * u ^ 2 / ((g : ℝ) * Real.rpow ε (3 / 2 : ℝ))
      rw [hεPow]
      dsimp only [C, L]
      field_simp [hgp.ne', hε.ne', hRoot.ne']
      ring_nf
      rw [show (Real.sqrt ε) ^ 4 = ε ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hε.le]]
      ring

end WP.V5.EndpointLargeRank
