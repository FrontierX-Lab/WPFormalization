import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.AllGenus
import Papers.WP.Proof.Local.CuspDominatedNonsimple.Source
import Papers.WP.Proof.Spectral.ActualOrbitalSplit.Literal
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability

/-! The original full actual ALL-genus cusp-dominated L1 endpoint.
Both SIMPLE and NS are genuine OWN suppliers, not result premises. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped _root_.Topology
namespace WP.V5.CuspComplete
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.OrbitalEndpoint WP.V5.OrbitalPartition
open WP.V5.ActualOrbitalSplit
/-- The exact original all-repetition orbital function, with normalization
n and the canonical full critical functional. No independent model scalar
or statistical assumption is added. -/
theorem original_full_orbital_cusp_dominated_l1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G) (Top : MulticurveTopology.{u, v, w, z} G H)
    (MI : MirzakhaniIntegration G H Top) (A : AmbientRealization H)
    (AC : AmbientCurveCompatibility A Top) (SB : SourceBundle A AC.complete_domain)
    (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun m => (gs m : ℝ) / (ns m : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (∀ᶠ m in atTop, Integrable (fun X : G.Moduli (gs m) (ns m) (fun _ => 0) =>
      huangPrimitiveOrbital H X f T / (ns m : ℝ)) (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m => ∫X : G.Moduli (gs m) (ns m) (fun _ => 0),
      |huangPrimitiveOrbital H X f T / (ns m : ℝ) - criticalOrbitalFunctional M f T|
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
  have hS:=WP.V5.PositiveFixedSimple.original_full_simple_cusp_dominated_l1
    H Top MI A AC SB gs ns hn hr f T B hf
  have hNS:=WP.V5.CuspDominatedNS.original_nonsimple_cusp_dominated_l1 A AC.complete_domain
    W0 Slices M N Top gs ns hn hr f T B hf
  let ES (m : ℕ) (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    fullStatistic H f X / (ns m : ℝ) - criticalSimpleFunctional P G f
  let EN (m : ℕ) (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    nonsimpleOrbital (A.model (gs m) (ns m) X) f T / (ns m : ℝ) - 
      criticalNonsimpleFunctional M f T
  have he (m : ℕ) :
      (fun X : G.Moduli (gs m) (ns m) (fun _ => 0) =>
        huangPrimitiveOrbital H X f T / (ns m : ℝ) - criticalOrbitalFunctional M f T) =
      fun X => ES m X+EN m X := by
    funext X
    rw [original_orbital_eq_simple_add_nonsimple A Top AC X f T B hf,add_div]
    unfold criticalOrbitalFunctional
    dsimp only [ES,EN]
    ring
  have hInts : ∀ᶠ m in atTop,
      Integrable (ES m) (wpProbability G (gs m) (ns m)) ∧
      Integrable (EN m) (wpProbability G (gs m) (ns m)) := by
    filter_upwards [hS.1,hNS.1,
      hn.eventually_ge_atTop 3]
      with m hs hn hnm
    let : IsProbabilityMeasure (wpProbability G (gs m) (ns m)) :=
      WP.V5.Spectral.SharpFirstMoment.positive_cusps_probability G (gs m) (ns m)
        (by unfold WP.Stable;omega) (by omega)
    exact ⟨hs.sub (integrable_const _),hn.sub (integrable_const _)⟩
  constructor
  · filter_upwards [hS.1,hNS.1] with m hs hn
    exact (hs.add hn).congr (Eventually.of_forall (fun X => by
      change fullStatistic H f X / (ns m : ℝ)+
        nonsimpleOrbital (A.model (gs m) (ns m) X) f T / (ns m : ℝ) =
        huangPrimitiveOrbital H X f T / (ns m : ℝ)
      rw [original_orbital_eq_simple_add_nonsimple A Top AC X f T B hf,add_div]))
  · have hU : Tendsto (fun m => (∫X, |ES m X| ∂wpProbability G (gs m) (ns m))+
        (∫X, |EN m X| ∂wpProbability G (gs m) (ns m))) atTop (𝓝 0) := by
      simpa only [add_zero] using hS.2.add hNS.2
    apply squeeze_zero' (Eventually.of_forall (fun m => integral_nonneg
      (fun X => abs_nonneg _))) ?_ hU
    filter_upwards [hInts] with m hm
    have ha : Integrable (fun X => |ES m X+EN m X|) (wpProbability G (gs m) (ns m)) :=
      (hm.1.add hm.2).abs
    have hb : Integrable (fun X => |ES m X|+|EN m X|) (wpProbability G (gs m) (ns m)) :=
      hm.1.abs.add hm.2.abs
    have hle := integral_mono ha hb (fun X => abs_add_le (ES m X) (EN m X))
    have hsum : (∫X, |ES m X|+|EN m X| ∂wpProbability G (gs m) (ns m)) =
        (∫X, |ES m X| ∂wpProbability G (gs m) (ns m))+
        (∫X, |EN m X| ∂wpProbability G (gs m) (ns m)) := integral_add hm.1.abs hm.2.abs
    change (∫X, |(fun Y => huangPrimitiveOrbital H Y f T / (ns m : ℝ) - 
      criticalOrbitalFunctional M f T) X| ∂wpProbability G (gs m) (ns m)) ≤ _
    rw [he,←hsum]
    exact hle

end WP.V5.CuspComplete
