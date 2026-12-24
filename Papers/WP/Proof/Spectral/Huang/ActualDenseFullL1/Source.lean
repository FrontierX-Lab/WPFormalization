import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Source
import Papers.WP.Proof.Local.DenseNonsimpleL1.Regime
import Papers.WP.Proof.Spectral.ActualOrbitalSplit.Literal

/-! Actual full signed orbital L1 in the cusp-dominated, diverging-genus
regime. Both summands refer to the SAME source and existing critical Ω. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.DenseFullL1
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.OrbitalEndpoint WP.V5.OrbitalPartition
open WP.V5.ActualOrbitalSplit WP.V5.DenseSimple WP.V5.DenseNonsimpleL1

/-- The exact original all-repetition orbital function, with normalization
n and the canonical full critical functional. No independent model scalar
or statistical assumption is added. -/
theorem original_full_orbital_dense_l1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G) (Top : MulticurveTopology.{u, v, w, z} G H)
    (MI : MirzakhaniIntegration G H Top) (A : AmbientRealization H)
    (AC : AmbientCurveCompatibility A Top) (SB : SourceBundle A AC.complete_domain)
    (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop atTop)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∀ᶠ m in atTop, Integrable (fun X : G.Moduli (gs m) (ns m) (fun _ => 0) =>
      huangPrimitiveOrbital H X f T / (ns m : ℝ)) (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m => ∫X : G.Moduli (gs m) (ns m) (fun _ => 0),
      |huangPrimitiveOrbital H X f T / (ns m : ℝ) - criticalOrbitalFunctional M f T|
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) := by
  have hcompact : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-T) (b:=T))
    intro x hx
    exact abs_le.mp (le_of_not_gt (fun h => hx (hf.2.2.2.2.2 x h)))
  have hS := original_full_simple_orbital_dense_l1 H Top MI A AC SB gs ns hg hd f hsm
    hcompact hf.2.2.2.1
  have hNS := original_nonsimple_cusp_dominated_l1_diverging_genus A AC.complete_domain
    W0 Slices M N Top gs ns hg (cusps_tendsto gs ns hg hd)
    (inverse_density_tendsto_zero gs ns hd) f T B hf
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
      actual_wp_probability_eventually (G:=G) gs ns hg (cusps_tendsto gs ns hg hd)]
      with m hs hn hp
    let : IsProbabilityMeasure (wpProbability G (gs m) (ns m)) := hp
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

end WP.V5.DenseFullL1
