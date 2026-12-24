import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.Compactification
import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.Moment
import Papers.WP.Proof.Spectral.Huang.ActualDenseFullL1.Regime
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Full

noncomputable section
set_option autoImplicit false
open scoped Topology
universe u v w z
namespace WP.V5.Spectral.CuspUniform
open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open MeasureTheory Filter Set WP.V5.Stage1.PositiveFunctional

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H Top)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
include Top MI A AC B W Slices M N

/-- The original full orbital statistic is genuinely integrable with an O(n)
absolute first moment uniformly for ALL sufficiently large genus and n/g>=a.
Both finite-density and dense regimes are discharged by actual proved L1.
No global all-g integrability projection or uniform-moment field is used. -/
theorem actual_full_orbital_uniform_first_moment (f : ℝ → ℝ) (T B0 : ℝ)
    (hf : HuangTest f T B0) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ g : ℕ, N ≤ g → ∀ n : ℕ, a * (g : ℝ) ≤ (n : ℝ) →
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          huangPrimitiveOrbital H X f T / (n : ℝ)) (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0),
          |huangPrimitiveOrbital H X f T / (n : ℝ)| ∂wpProbability G g n) ≤ C := by
  apply uniform_property_and_bound
    (fun g n => ∫ X : G.Moduli g n (fun _ => 0),
      |huangPrimitiveOrbital H X f T / (n : ℝ)| ∂wpProbability G g n)
    (fun g n => Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      huangPrimitiveOrbital H X f T / (n : ℝ)) (wpProbability G g n)) a ha
  · intro gs ns hg lam hlam hd
    have hn := WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density gs ns hg lam hlam hd
    have hp := WP.V5.DenseSimple.actual_wp_probability_eventually (G := G) gs ns hg hn
    obtain ⟨hInt, hL1⟩ := WP.V5.NonsimpleL2.original_full_orbital_l1 H Top MI A AC
      B W Slices M N gs ns hg lam hlam hd f T B0 hf hsm
    obtain ⟨K, _hK, hBound⟩ := eventual_absolute_moment
      (fun i => wpProbability G (gs i) (ns i))
      (fun i X => huangPrimitiveOrbital H X f T / (gs i : ℝ)) hp hInt
      (orbitalFunctional M lam f T) hL1
    refine ⟨K / (lam / 2), ?_⟩
    filter_upwards [hInt, hBound, hg.eventually_ge_atTop 3,
      (tendsto_order.mp hd).1 (lam / 2) (by linarith)] with i hi hKi hgi hdi
    have hgp : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
    have hden : lam / 2 * (gs i : ℝ) ≤ (ns i : ℝ) :=
      ((lt_div_iff₀ hgp).mp hdi).le
    have hnp : 0 < (ns i : ℝ) := (mul_pos (by linarith) hgp).trans_le hden
    constructor
    · have he : (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
          huangPrimitiveOrbital H X f T / (ns i : ℝ)) =
          fun X => (huangPrimitiveOrbital H X f T / (gs i : ℝ)) *
            ((gs i : ℝ) / (ns i : ℝ)) := by
        funext X
        field_simp
      rw [he]
      exact hi.mul_const _
    · exact rescale_absolute_moment (wpProbability G (gs i) (ns i))
        (fun X => huangPrimitiveOrbital H X f T) (gs i : ℝ) (ns i : ℝ) (lam / 2) K
        hgp hnp (by linarith) hden hKi
  · intro gs ns hg hn hr
    have hp := WP.V5.DenseSimple.actual_wp_probability_eventually (G := G) gs ns hg hn
    obtain ⟨hInt, hL1⟩ :=
      WP.V5.DenseFullL1.original_full_orbital_cusp_dominated_l1_diverging_genus H Top MI
        A AC B W Slices M N gs ns hg hn hr f T B0 hf hsm
    obtain ⟨K, _hK, hBound⟩ := eventual_absolute_moment
      (fun i => wpProbability G (gs i) (ns i))
      (fun i X => huangPrimitiveOrbital H X f T / (ns i : ℝ)) hp hInt
      (WP.V5.Stage1.OrbitalEndpoint.criticalOrbitalFunctional M f T) hL1
    exact ⟨K, hInt.and hBound⟩

end WP.V5.Spectral.CuspUniform
