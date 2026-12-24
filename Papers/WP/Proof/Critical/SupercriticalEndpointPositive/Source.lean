import Papers.WP.Proof.Critical.SupercriticalEndpointPositive.Integral
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.AllSourceRanks

/-! The endpoint probability of all competing cuts with two positive-genus sides. -/

noncomputable section
set_option autoImplicit false
universe u v w z
namespace WP.V5.DenseGeometry.EndpointPositive
open Set WP.External WP.Critical WP.V5.CompetingCuts
open scoped ENNReal

/-- The Q.1 positive-genus contribution on the same WP law, with the original
orbit families and all Euler-admissible ranks. -/
theorem positive_source_endpoint_probability
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T) :
    ∃ C d K : ℝ, 0 < C ∧ 0 < d ∧ 1 ≤ K ∧
      ∃ g₀ : ℕ, 17 ≤ g₀ ∧ ∀ g n : ℕ, g₀ ≤ g → K * (g : ℝ) ≤ n →
      ∀ u ∈ Icc (0 : ℝ) (d * denseEpsilon g n),
        wpProbability G g n (allPositiveSourceEvent T g n u) ≤
          ENNReal.ofReal (C * u^2 / ((g : ℝ) * Real.rpow (denseEpsilon g n) (3/2 : ℝ))) := by
  obtain ⟨C,d,K,hC,hd,hK,g₀,hg₀,hbound⟩ := all_positive_integrals_endpoint P
  refine ⟨C,d,K,hC,hd,hK,g₀,hg₀,?_⟩
  intro g n hg hng u hu
  have hg17 : 17 ≤ g := hg₀.trans hg
  have hgn : g ≤ n := by
    have h : (g : ℝ) ≤ n := by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (α := ℝ) g)).trans hng
    exact_mod_cast h
  exact (all_positive_source_bound T MI RG (by omega) (by omega) u hu.1).trans
    (ENNReal.ofReal_le_ofReal (hbound g n hg hng u hu (g+1)))

end WP.V5.DenseGeometry.EndpointPositive
