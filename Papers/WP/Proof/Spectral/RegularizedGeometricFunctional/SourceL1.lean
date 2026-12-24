import Papers.WP.Proof.Spectral.RegularizedGeometricFunctional.Definitions
import Papers.WP.Proof.Spectral.Huang.AllGenusCuspCompletion.Orbital
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.Full

/-! The common n-normalized actual fixed-support orbital law for the
geometric heat step of (19.12). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.RegularizedGeometric

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open scoped _root_.Topology

/-- For the actual fixed-support orbital statistic, one n-normalized law
covers (g/n	o	heta) including (	heta=0) and bounded genus. The positive
branch uses the original genus normalization from Appendix T, with the
same physical orbital functional as its limit. -/
theorem actual_geometric_functional_L1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W : ClassicalWPSource SB)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (f : ℝ → ℝ) (R B : ℝ) (hf : HuangTest f R B) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      huangPrimitiveOrbital H X f R / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X f R / (ns i : ℝ) - geometricFunctional M θ f R|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  rcases hθ.eq_or_lt with hzero | hpos
  · subst θ
    rw [geometricFunctional_zero]
    exact WP.V5.CuspComplete.original_full_orbital_cusp_dominated_l1 H T MI A AC SB W S M N
      gs ns hn hRate f R B hf
  let r (i : ℕ) := (gs i : ℝ) / (ns i : ℝ)
  have hCastN : Tendsto (fun i => (ns i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hGenusReal : Tendsto (fun i => (gs i : ℝ)) atTop atTop := by
    have h := hCastN.const_mul_atTop (show 0 < θ/2 by positivity)
    apply tendsto_atTop_mono' atTop ?_ h
    filter_upwards [hRate.eventually (Ici_mem_nhds (show θ/2 < θ by linarith)),
      hn.eventually_ge_atTop 1] with i hi hni
    have hp : 0 < (ns i : ℝ) := by exact_mod_cast (show 0 < ns i by omega)
    exact (le_div_iff₀ hp).mp hi
  have hg : Tendsto gs atTop atTop := tendsto_natCast_atTop_iff.mp hGenusReal
  have hInv : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 θ⁻¹) := by
    simpa only [inv_div] using hRate.inv₀ hpos.ne'
  obtain ⟨hI,hLim⟩ := WP.V5.NonsimpleL2.original_full_orbital_l1 H T MI A AC SB W S M N
    gs ns hg θ⁻¹ (inv_pos.mpr hpos) hInv f R B hf hsmooth
  let μ := WP.V5.Stage1.PositiveFunctional.orbitalFunctional M θ⁻¹ f R
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let Y (i : ℕ) (X : Ω i) := huangPrimitiveOrbital H X f R / (gs i : ℝ)
  let Z (i : ℕ) (X : Ω i) := huangPrimitiveOrbital H X f R / (ns i : ℝ)
  have he : ∀ᶠ i in atTop, ∀ X : Ω i, Z i X = r i * Y i X := by
    filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 1] with i hi hni X
    have hx : (gs i : ℝ) ≠ 0 := by exact_mod_cast (show gs i ≠ 0 by omega)
    have hnz : (ns i : ℝ) ≠ 0 := by exact_mod_cast (show ns i ≠ 0 by omega)
    dsimp [r,Y,Z]
    field_simp
  constructor
  · filter_upwards [hI,he] with i hi hei
    exact (hi.const_mul (r i)).congr (ae_of_all _ (fun X => (hei X).symm))
  rw [geometricFunctional_pos M θ hpos]
  change Tendsto (fun i => ∫ X, |Z i X - θ * μ| ∂p i) atTop (𝓝 0)
  have hR₀ : Tendsto r atTop (𝓝 θ) := hRate
  have hY₀ : Tendsto (fun i => ∫ X, |Y i X - μ| ∂p i) atTop (𝓝 0) := hLim
  have hb := (hR₀.abs.mul hY₀).add (((hR₀.sub (tendsto_const_nhds (x:=θ))).mul_const μ).abs)
  simp only [mul_zero, zero_mul, sub_self, zero_add, abs_zero] at hb
  refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => abs_nonneg _))) ?_ hb
  filter_upwards [hI,he,hn.eventually_ge_atTop 3] with i hi hei hni
  let _ : IsProbabilityMeasure (p i) := positive_cusps_probability G (gs i) (ns i)
    (by unfold WP.Stable; omega) (by omega)
  change Integrable (Y i) (p i) at hi
  have hD := (hi.sub (integrable_const μ)).abs
  have hM : Integrable (fun X => |Z i X - θ * μ|) (p i) := by
    apply ((hi.const_mul (r i)).sub (integrable_const (θ * μ))).abs.congr
    exact ae_of_all _ (fun X => congrArg (fun q : ℝ => |q - θ*μ|) (hei X).symm)
  have hSimple (X : Ω i) : |Z i X - θ*μ| ≤ |r i| * |Y i X - μ| + |(r i - θ)*μ| := by
    rw [hei X, show r i * Y i X - θ*μ = r i * (Y i X - μ) + (r i - θ)*μ by ring]
    simpa only [abs_mul] using abs_add_le (r i * (Y i X - μ)) ((r i - θ)*μ)
  change (∫ X, |Z i X - θ * μ| ∂p i) ≤ |r i| * (∫ X, |Y i X - μ| ∂p i) + |(r i - θ) * μ|
  calc
    _ ≤ ∫ X, |r i| * |Y i X - μ| + |(r i - θ)*μ| ∂p i :=
      integral_mono hM ((hD.const_mul _).add (integrable_const _)) hSimple
    _ = _ := by
      have he := integral_add (hD.const_mul |r i|) (integrable_const (|(r i - θ)*μ|))
      simp only [Pi.sub_apply,integral_const_mul,integral_const,Measure.real_def,measure_univ,
        ENNReal.toReal_one,one_smul] at he
      exact he

end WP.V5.Stage1.RegularizedGeometric
