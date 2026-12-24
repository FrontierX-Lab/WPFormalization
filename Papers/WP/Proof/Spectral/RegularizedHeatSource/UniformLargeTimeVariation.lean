import Papers.WP.Proof.Spectral.RegularizedHeatSource.LargeTimeVariation
import Mathlib.Topology.Sequences

/-! Uniformity on bounded WP genus/cusp windows for the large-time
variation bounds. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- Uniform high-energy (V.15) bound for all (g\le\alpha n) and all
sufficiently large (n). Compactness of the density interval upgrades
the existing same-source convergent-sequence estimate. -/
theorem actual_wp_uniform_expected_high_energy_exponential
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      ∀ (B : ℝ≥0) (t : ℝ), 1 ≤ t →
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          actualWpVariationHeatTail W hGraph E hE X t B) (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0),
          actualWpVariationHeatTail W hGraph E hE X t B ∂wpProbability G g n) ≤
          C * Real.exp (-(t-1)*(B:ℝ)) := by
  classical
  let tailOk (g n : ℕ) (C : ℝ) :=
    ∀ (B : ℝ≥0) (t : ℝ), 1 ≤ t →
      Integrable (fun X : G.Moduli g n (fun _ => 0) =>
        actualWpVariationHeatTail W hGraph E hE X t B) (wpProbability G g n) ∧
      (∫ X : G.Moduli g n (fun _ => 0),
        actualWpVariationHeatTail W hGraph E hE X t B ∂wpProbability G g n) ≤
        C * Real.exp (-(t-1)*(B:ℝ))
  change ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) → tailOk g n C
  by_contra h
  have hFail (i : ℕ) :
      ∃ g n : ℕ, i+3 ≤ n ∧ (g : ℝ) ≤ α*(n : ℝ) ∧ ¬ tailOk g n ((i:ℝ)+1) := by
    by_contra! hgood
    exact h ⟨(i:ℝ)+1,by positivity,i+3,by omega,hgood⟩
  choose gs ns hn hr hb using hFail
  have hnlim : Tendsto ns atTop atTop := by
    apply tendsto_atTop_mono (fun i => show i ≤ ns i from (Nat.le_add_right i 3).trans (hn i))
    exact tendsto_id
  let ρ (i : ℕ) := (gs i : ℝ)/(ns i : ℝ)
  have hρ (i : ℕ) : ρ i ∈ Icc 0 α := by
    have hnR : 0 < (ns i : ℝ) := by exact_mod_cast (show 0 < ns i by have := hn i; omega)
    exact ⟨by dsimp [ρ]; positivity, (div_le_iff₀ hnR).mpr (hr i)⟩
  obtain ⟨θ,hθ,φ,hφ,hlim⟩ := (isCompact_Icc : IsCompact (Icc 0 α)).tendsto_subseq hρ
  obtain ⟨C,hC,hEventually⟩ := actual_wp_expected_high_energy_exponential W hGraph E hE
    T MI AC S M N (gs ∘ φ) (ns ∘ φ) (hnlim.comp hφ.tendsto_atTop) θ hθ.1 hlim
  obtain ⟨k,hk⟩ := exists_nat_ge C
  have hCast : ∀ᶠ i in atTop, C ≤ (φ i : ℝ)+1 :=
    (hφ.tendsto_atTop.eventually_ge_atTop k).mono (fun i hi =>
      hk.trans (by
        have hiR : (k:ℝ) ≤ (φ i:ℝ) := by exact_mod_cast hi
        linarith))
  have hEventually' : ∀ᶠ i in atTop, tailOk (gs (φ i)) (ns (φ i)) ((φ i : ℝ)+1) := by
    filter_upwards [hEventually,hCast] with i hi hCast
    intro B t ht
    exact ⟨(hi B t ht).1, (hi B t ht).2.trans
      (mul_le_mul_of_nonneg_right hCast (Real.exp_pos _).le)⟩
  obtain ⟨i,hi⟩ := hEventually'.exists
  exact hb (φ i) hi

end WP.V5.Stage1.RegularizedHeat
