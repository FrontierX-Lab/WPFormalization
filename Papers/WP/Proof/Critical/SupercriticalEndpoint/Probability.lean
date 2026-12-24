import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.MinimalSeparating
import Papers.WP.Proof.Critical.SupercriticalEndpoint.Assembly
import Papers.WP.Proof.Critical.SupercriticalEndpointPositive.Source
import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.Complete
import Papers.WP.Proof.Critical.SupercriticalEndpointLargeRank.Probability
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCoefficientBase

/-! The original common-boundary event in (Q.1), with all three source
branches at the same exact integer saddle. -/

noncomputable section
set_option autoImplicit false

universe u v w z

namespace WP.V5.EndpointCuts
open Set MeasureTheory WP.External WP.Critical WP.V5.CompetingCuts WP.V5.CommonBoundary
open WP.V5.DenseGeometry WP.V5.EndpointPlanar WP.V5.EndpointLargeRank
open WP.V5.DenseGeometry.EndpointPositive
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open scoped ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC Cuts in
/-- Equation (Q.1) for the author-revised common-boundary cuts. One
measurable event covers the literal physical event on the actual WP law
and satisfies the same bound, uniformly throughout the endpoint range. -/
theorem original_q_common_boundary_probability_bound
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T) :
    ∃ C c M : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ M ∧
      ∃ g₀ : ℕ, 3 ≤ g₀ ∧ ∀ g n : ℕ, g₀ ≤ g → M ≤ (n : ℝ) / g →
        ∀ u ∈ Ioc (0 : ℝ) (c * denseEpsilon g n),
          let bound := ENNReal.ofReal (C * (u ^ 4 / (denseEpsilon g n) ^ 3 +
            u ^ 2 / ((g : ℝ) * Real.rpow (denseEpsilon g n) (3 / 2 : ℝ))))
          MeasurableSet (actualTwoSideCompetingEvent A T g n u) ∧
          physicalCommonBoundaryCompetingEvent A g n u ⊆ actualTwoSideCompetingEvent A T g n u ∧
          wpProbability G g n (actualTwoSideCompetingEvent A T g n u) ≤ bound ∧
          wpProbability G g n (physicalCommonBoundaryCompetingEvent A g n u) ≤ bound := by
  obtain ⟨Cp, dp, Kp, hCp, hdp, hKp, gp, hgp, hP⟩ := positive_source_endpoint_probability T MI RG
  obtain ⟨Cs, Ks, ds, hCs, hKs, hds, gs, hgs, hS⟩ := all_small_planar_endpoint_integrals_uniform P
  obtain ⟨Cl, Kl, hCl, _, gl, _, hL⟩ := endpoint_large_rank_probability T MI RG
  let c := min 1 (min dp ds)
  let M := max Kp (max Ks Kl)
  let g₀ := max gp (max gs gl)
  let C := Cp + Cs + Cl
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hM₁ : 1 ≤ M := hKp.trans (le_max_left _ _)
  have hg₀ : 3 ≤ g₀ := (show 3 ≤ gp by omega).trans (le_max_left _ _)
  refine ⟨C, c, M, by dsimp [C]; positivity, lt_min (by norm_num) (lt_min hdp hds),
    hc₁, hM₁, g₀, hg₀, ?_⟩
  intro g n hg hng u hu
  have hg₃ := hg₀.trans hg
  have hgr : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hgn : g ≤ n := by
    have hn₁ := (le_div_iff₀ hgr).mp (hM₁.trans hng)
    rw [one_mul] at hn₁
    exact_mod_cast hn₁
  have hε := (WP.V5.DenseCapCount.dense_parameters_positive P g n
    (by omega) (by omega)).2.1
  have hp := hP g n ((le_max_left _ _).trans hg)
    ((le_div_iff₀ hgr).mp ((le_max_left _ _).trans hng)) u
    ⟨hu.1.le, hu.2.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hε.le)⟩
  have hsNumeric := hS g n ((le_max_left _ _).trans ((le_max_right _ _).trans hg))
    ((le_div_iff₀ hgr).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hng))) u
    ⟨hu.1.le, hu.2.trans (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hε.le)⟩
  have hs := (all_small_planar_source_bound T MI RG hg₃ (by omega) u hu.1.le).trans
    (ENNReal.ofReal_le_ofReal hsNumeric)
  have hl := hL g n ((le_max_right _ _).trans ((le_max_right _ _).trans hg))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hng)) u
    ⟨hu.1, hu.2.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hc₁ hε.le)⟩
  let S : ℝ := u ^ 4 / (denseEpsilon g n) ^ 3
  let R : ℝ := u ^ 2 / ((g : ℝ) * Real.rpow (denseEpsilon g n) (3 / 2 : ℝ))
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have htotal : wpProbability G g n (actualTwoSideCompetingEvent A T g n u) ≤
      ENNReal.ofReal (C * (S + R)) := by
    calc
      _ ≤ _ := actual_competing_probability_le_branch_sum A T AC Cuts hg₃ hu.1.le
      _ ≤ ENNReal.ofReal (Cp * R) + ENNReal.ofReal (Cs * S) + ENNReal.ofReal (Cl * R) := by
        dsimp only [S, R]
        simpa only [mul_div_assoc] using add_le_add (add_le_add hp hs) hl
      _ = ENNReal.ofReal (Cp * R + Cs * S + Cl * R) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (C * (S + R)) := ENNReal.ofReal_le_ofReal (by
        dsimp only [C]
        nlinarith [mul_nonneg hCp.le hS0, mul_nonneg hCs.le hR0, mul_nonneg hCl.le hS0])
  have hcover := physical_common_boundary_event_subset A T AC Cuts
    (g := g) (n := n) (by omega) hu.1.le
  exact ⟨actual_common_boundary_event_measurable T A AC Cuts MI g n u,
    hcover, htotal, (measure_mono hcover).trans htotal⟩

include AC Cuts in
/-- The literal original WP event of competing common-boundary cuts is
    measurable and obeys the uniform bound of (Q.1). -/
theorem original_q_physical_common_boundary_probability_bound
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T) :
    ∃ C c M : ℝ, 0 < C ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ M ∧
      ∃ g₀ : ℕ, 3 ≤ g₀ ∧ ∀ g n : ℕ, g₀ ≤ g → M ≤ (n : ℝ) / g →
        ∀ u ∈ Ioc (0 : ℝ) (c * denseEpsilon g n),
          let bound := ENNReal.ofReal (C * (u ^ 4 / (denseEpsilon g n) ^ 3 +
            u ^ 2 / ((g : ℝ) * Real.rpow (denseEpsilon g n) (3 / 2 : ℝ))))
          MeasurableSet (physicalCommonBoundaryCompetingEvent A g n u) ∧
          wpProbability G g n (physicalCommonBoundaryCompetingEvent A g n u) ≤ bound := by
  obtain ⟨C,c,M,hC,hc,hc₁,hM,g₀,hg₀,h⟩ :=
    original_q_common_boundary_probability_bound A T AC Cuts MI RG
  refine ⟨C,c,M,hC,hc,hc₁,hM,g₀,hg₀,?_⟩
  intro g n hg hn u hu
  rw [physical_competing_event_eq_original A T AC Cuts (by omega) hu.1.le]
  exact ⟨(h g n hg hn u hu).1, (h g n hg hn u hu).2.2.1⟩

end WP.V5.EndpointCuts
