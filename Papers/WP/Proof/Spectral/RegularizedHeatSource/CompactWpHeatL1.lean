import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactOrbitalBridge
import Papers.WP.Proof.Spectral.RegularizedGeometricFunctional.SourceL1
import Papers.WP.Proof.Spectral.ActualSimpleHeat.SmoothEvenHeatCutoffs
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters
import Papers.WP.Proof.Geometry.CoherentSL.Area

/-! The actual WP law on the original complex heat orbital sums at a fixed
smooth length cutoff. This is the compact-length input of (19.12). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w z

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedGeometric SimpleHeat
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB)

theorem compact_HuangTest (f : ℝ → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hcont : Continuous f) (heven : Function.Even f) (hout : ∀ x, R < |x| → f x = 0) :
    ∃ B : ℝ, HuangTest f R B := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B 0,hR,le_max_right _ _,hcont.measurable,heven,?_,hout⟩
  intro x
  by_cases hx : x ∈ Icc (-R) R
  · exact (by simpa only [Real.norm_eq_abs] using hB x hx : |f x| ≤ B).trans (le_max_left _ _)
  · have hp : R < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    rw [hout _ hp,abs_zero]
    exact le_max_right _ _

/-- Compact-length orbital heat on the fixed WP source lift. The finite
native sum retains all positive repetitions and both orientations. -/
def actualWpCompactHeatOrbital {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (R : ℝ) (hR : 2 ≤ R) (z : ℂ) : ℂ :=
  if hs : WP.Stable g n then
    actualCompactHeatOrbital (sourceLift W g n hs X).group
      (source_lift_finite_area (A.model g n X).surface (hc g n X)
        (sourceLift W g n hs X)) (R+1) (heatCutoff R hR) z
  else 0

/-- The actual n-normalized fixed-cutoff heat statistic converges in
complex L¹ to the original compact geometric functional. Its zero-density
branch includes any bounded genus sequence allowed by the paper. -/
theorem actual_wp_compact_heat_orbital_L1
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (R : ℝ) (hR : 2 ≤ R) (z : ℂ) :
    let limit : ℂ :=
      (geometricFunctional M θ (heatCutoffTestRe R hR z) (R+1) : ℂ) +
        (geometricFunctional M θ (heatCutoffTestIm R hR z) (R+1) : ℂ) * Complex.I
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      actualWpCompactHeatOrbital W X R hR z / (ns i : ℂ))
      (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      ‖actualWpCompactHeatOrbital W X R hR z / (ns i : ℂ) - limit‖
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  let f := heatCutoffTestRe R hR z
  let g := heatCutoffTestIm R hR z
  have hCut (x : ℝ) (hx : R+1 < |x|) : heatCutoff R hR x = 0 := by
    apply (heatCutoff R hR).zero_of_le_dist
    change R+1 ≤ dist x (0:ℝ)
    simpa only [dist_zero_right,Real.norm_eq_abs] using hx.le
  have hf := heatCutoffTestRe_contDiff R hR z
  have hg := heatCutoffTestIm_contDiff R hR z
  obtain ⟨Bf,hBf⟩ := compact_HuangTest f (R+1) (by linarith) hf.continuous
    (heatCutoffTestRe_even R hR z) (fun x hx => by simp [f,heatCutoffTestRe,hCut x hx])
  obtain ⟨Bg,hBg⟩ := compact_HuangTest g (R+1) (by linarith) hg.continuous
    (heatCutoffTestIm_even R hR z) (fun x hx => by simp [g,heatCutoffTestIm,hCut x hx])
  obtain ⟨hIF,hLF⟩ := actual_geometric_functional_L1 H T MI A AC SB W S M N
    gs ns hn θ hθ hRate f (R+1) Bf hBf hf
  obtain ⟨hIG,hLG⟩ := actual_geometric_functional_L1 H T MI A AC SB W S M N
    gs ns hn θ hθ hRate g (R+1) Bg hBg hg
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let Y (i : ℕ) (X : Ω i) := actualWpCompactHeatOrbital W X R hR z / (ns i : ℂ)
  let Yf (i : ℕ) (X : Ω i) := huangPrimitiveOrbital H X f (R+1) / (ns i : ℝ)
  let Yg (i : ℕ) (X : Ω i) := huangPrimitiveOrbital H X g (R+1) / (ns i : ℝ)
  let A₁ := geometricFunctional M θ f (R+1)
  let A₂ := geometricFunctional M θ g (R+1)
  let limit : ℂ := (A₁:ℂ) + (A₂:ℂ)*Complex.I
  have he : ∀ᶠ i in atTop, ∀ X : Ω i,
      (Y i X).re = Yf i X ∧ (Y i X).im = Yg i X := by
    filter_upwards [hn.eventually_ge_atTop 3] with i hi X
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    let l := sourceLift W (gs i) (ns i) hs X
    have hfin := source_lift_finite_area (A.model (gs i) (ns i) X).surface
      (hc (gs i) (ns i) X) l
    have hh := actual_compact_heat_orbital_components A T AC X l hfin (R+1) (heatCutoff R hR) z
    unfold Y actualWpCompactHeatOrbital
    rw [dite_eq_left hs, ←Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact ⟨congrArg (· / (ns i : ℝ)) hh.1,congrArg (· / (ns i : ℝ)) hh.2⟩
  have hI : ∀ᶠ i in atTop, Integrable (Y i) (p i) := by
    filter_upwards [hIF,hIG,he] with i hiF hiG hei
    change Integrable (Yf i) (p i) at hiF
    change Integrable (Yg i) (p i) at hiG
    refine ((hiF.ofReal (𝕜:=ℂ)).add ((hiG.ofReal (𝕜:=ℂ)).mul_const Complex.I)).congr ?_
    exact ae_of_all _ (fun X => by
      change (Yf i X : ℂ) + (Yg i X : ℂ) * Complex.I = Y i X
      rw [←(hei X).1,←(hei X).2]
      exact Complex.re_add_im _)
  refine ⟨hI,?_⟩
  have hLimitRe : limit.re = A₁ := by simp [limit]
  have hLimitIm : limit.im = A₂ := by simp [limit]
  have hBound := hLF.add hLG
  rw [add_zero] at hBound
  change Tendsto (fun i => ∫ X, ‖Y i X - limit‖ ∂p i) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_ hBound
  filter_upwards [hIF,hIG,hI,he,hn.eventually_ge_atTop 3] with i hiF hiG hi hei hni
  let _ : IsProbabilityMeasure (p i) := positive_cusps_probability G (gs i) (ns i)
    (by unfold WP.Stable; omega) (by omega)
  change Integrable (Yf i) (p i) at hiF
  change Integrable (Yg i) (p i) at hiG
  have hf := (hiF.sub (integrable_const A₁)).abs
  have hg := (hiG.sub (integrable_const A₂)).abs
  change Integrable (fun X => |Yf i X - A₁|) (p i) at hf
  change Integrable (fun X => |Yg i X - A₂|) (p i) at hg
  change (∫ X, ‖Y i X - limit‖ ∂p i) ≤ (∫ X, |Yf i X - A₁| ∂p i) + (∫ X, |Yg i X - A₂| ∂p i)
  rw [←integral_add hf hg]
  exact integral_mono (hi.sub (integrable_const limit)).norm (hf.add hg) (fun X => by
    have hh := Complex.norm_le_abs_re_add_abs_im (Y i X - limit)
    rwa [Complex.sub_re,Complex.sub_im,(hei X).1,(hei X).2,hLimitRe,hLimitIm] at hh)

end WP.V5.Stage1.RegularizedHeat
