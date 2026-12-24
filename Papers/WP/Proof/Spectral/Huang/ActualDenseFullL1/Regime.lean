import Papers.WP.Proof.Spectral.Huang.ActualDenseFullL1.Source

/-! The paper's cusp-dominated regime with diverging genus. Reciprocal
ratios are used only after eventual positivity of both integers is proved. -/
set_option autoImplicit false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.DenseFullL1
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Stage1.OrbitalEndpoint

/-- Actual all-repetition Eq.(19.4) L1 on the cusp-dominated branch with
genus diverging. Fixed-genus and genus-zero cases are not inferred. -/
theorem original_full_orbital_cusp_dominated_l1_diverging_genus
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    (H : HyperbolicCurveGeometry.{u, v, w} G) (Top : MulticurveTopology.{u, v, w, z} G H)
    (MI : MirzakhaniIntegration G H Top) (A : AmbientRealization H)
    (AC : AmbientCurveCompatibility A Top) (SB : SourceBundle A AC.complete_domain)
    (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun m => (gs m : ℝ) / (ns m : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∀ᶠ m in atTop, Integrable (fun X : G.Moduli (gs m) (ns m) (fun _ => 0) =>
      huangPrimitiveOrbital H X f T / (ns m : ℝ)) (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m => ∫X : G.Moduli (gs m) (ns m) (fun _ => 0),
      |huangPrimitiveOrbital H X f T / (ns m : ℝ) - criticalOrbitalFunctional M f T|
        ∂wpProbability G (gs m) (ns m)) atTop (𝓝 0) :=
  original_full_orbital_dense_l1 H Top MI A AC SB W0 Slices M N gs ns hg
    (WP.V5.DenseNonsimpleL1.dense_ratio_of_cusp_regime gs ns hg hn hr) f T B hf hsm

end WP.V5.DenseFullL1
