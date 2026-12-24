import Papers.WP.Proof.Spectral.RegularizedHeatSource.FullWpHeatL1
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalExceptional.ActualResidues
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.OrientedHeat

/-! Pointwise WP convergence of the actual signed spectral heat in (19.12).
Both heat integrals use the fixed signed Radon representative of (19.9). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)

/-- The actual integral of the heat function against the canonical signed
Radon pair on the actual WP source surface. -/
def actualWpRegularizedHeat (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (z : ℂ) : ℂ :=
  if hs : WP.Stable g n then
    let l := sourceLift W g n hs X
    let C := (literalCuspData W hGraph).atlas g n hs X
    let μ := actualPositiveEnergyMeasure l.group C (E g n hs X) (hGraph g n hs X)
    let ν := actualNegativeEnergyMeasure l.group C (E g n hs X)
    (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂μ) -
      (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂ν)
  else 0

/-- The source-spectral integral uses the area and orbital series of the
same lifted surface. The normalizing area is its proved Gauss--Bonnet value. -/
theorem actual_wp_regularized_heat_identity (E : SourceEisensteinFamily W hGraph)
    (hE : SourceEisensteinIdentification W hGraph E) {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (z : ℂ) (hz : 0 < z.re) :
    actualWpRegularizedHeat W hGraph E hE X z =
      ((2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)) : ℝ) : ℂ)*hyperbolicPlaneHeatDensity z +
        actualWpFullHeatOrbital W X z := by
  rw [actualWpRegularizedHeat,dite_eq_left hs,actualWpFullHeatOrbital,dite_eq_left hs]
  let l := sourceLift W g n hs X
  let C := (literalCuspData W hGraph).atlas g n hs X
  have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) l
  have h := actualNNReal_heat_geometric_identity l.group C (E g n hs X) (hGraph g n hs X)
    (hE g n hs X) hf z hz
  have hArea : OrbitSurface.area l.group univ = (A.model g n X).surface.area univ := by
    have hm := (sourceIsometry_area (A.model g n X).surface (hc g n X) l).measure_preimage
      (s:=univ) MeasurableSet.univ
    simpa only [preimage_univ] using hm
  have hgn : (2 : ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
  have hpos : 0 ≤ 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  rw [hArea,←SB.area_eq_source g n hs X,SB.actualArea g n hs X,ENNReal.toReal_ofReal hpos] at h
  exact h

/-- Actual pointwise n-normalized spectral heat convergence in (19.12),
including the explicit hyperbolic-plane term and the length-cutoff limit. -/
theorem actual_wp_regularized_spectral_heat_L1
    (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (z : ℂ) (hz : 0 < z.re) :
    ∃ limit : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R z) atTop (𝓝 limit) ∧
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        ‖actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ) -
          (((2*Real.pi*(1+2*θ) : ℝ) : ℂ)*hyperbolicPlaneHeatDensity z + limit)‖
          ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨limit,hlim,hI,hL⟩ := actual_wp_full_heat_orbital_L1 W T MI AC S M N gs ns hn θ hθ hRate z hz
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let F (i : ℕ) (X : Ω i) := actualWpFullHeatOrbital W X z / (ns i : ℂ)
  let Y (i : ℕ) (X : Ω i) := actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ)
  let d (i : ℕ) : ℝ := (2*Real.pi*((2*(gs i:ℝ)-2+(ns i:ℝ))/(ns i:ℝ)))
  let D (i : ℕ) := (d i : ℂ)*hyperbolicPlaneHeatDensity z
  let Dlim := ((2*Real.pi*(1+2*θ):ℝ):ℂ)*hyperbolicPlaneHeatDensity z
  have hn' := hn.eventually_ge_atTop 3
  have hEq : ∀ᶠ i in atTop, ∀ X : Ω i, Y i X = D i+F i X := by
    filter_upwards [hn'] with i hni X
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    unfold Y D d F
    rw [actual_wp_regularized_heat_identity W hGraph E hE hs X z hz,add_div]
    push_cast
    ring
  have hRI : ∀ᶠ i in atTop, Integrable (Y i) (p i) := by
    filter_upwards [hI,hn',hEq] with i hi hni hEq
    let _ := positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) (by omega)
    exact ((integrable_const (D i)).add hi).congr (ae_of_all _ (fun X => (hEq X).symm))
  have hN : Tendsto (fun i => (ns i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hN0 : Tendsto (fun i => (2:ℝ)/(ns i:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hN).const_mul (2:ℝ)
  have hDt : Tendsto d atTop (𝓝 (2*Real.pi*(1+2*θ))) := by
    have h' := (((hRate.const_mul 2).sub hN0).add_const 1).const_mul (2*Real.pi)
    rw [sub_zero,add_comm (2*θ) 1] at h'
    apply h'.congr'
    filter_upwards [hn'] with i hni
    have hne : (ns i:ℝ) ≠ 0 := by exact_mod_cast (by omega : ns i ≠ 0)
    dsimp [d]
    rw [add_div,sub_div,mul_div_assoc,div_self hne]
  have hD : Tendsto D atTop (𝓝 Dlim) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hDt).mul_const _
  have hD0 : Tendsto (fun i => ‖D i-Dlim‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hD.sub (tendsto_const_nhds (x:=Dlim))).norm
  refine ⟨limit,hlim,hRI,?_⟩
  have hBound := hL.add hD0
  rw [add_zero] at hBound
  apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _)))
    ?_ hBound
  filter_upwards [hI,hRI,hn',hEq] with i hi hRi hni hiEq
  let _ := positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable; omega) (by omega)
  change (∫ X, ‖Y i X-(Dlim+limit)‖ ∂p i) ≤ (∫ X, ‖F i X-limit‖ ∂p i)+‖D i-Dlim‖
  have hInt : Integrable (fun X => ‖F i X-limit‖) (p i) := (hi.sub (integrable_const limit)).norm
  have hconst : Integrable (fun _ : Ω i => ‖D i-Dlim‖) (p i) := integrable_const _
  have hYInt : Integrable (fun X => ‖Y i X-(Dlim+limit)‖) (p i) :=
    (hRi.sub (integrable_const (Dlim+limit))).norm
  have hh := integral_mono hYInt (hInt.add hconst)
    (fun X => by
      change ‖Y i X-(Dlim+limit)‖ ≤ ‖F i X-limit‖+‖D i-Dlim‖
      rw [hiEq X,show D i+F i X-(Dlim+limit)= (F i X-limit)+(D i-Dlim) by ring]
      exact norm_add_le _ _)
  dsimp only [Pi.add_apply] at hh
  rw [integral_add hInt hconst] at hh
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hh

end WP.V5.Stage1.RegularizedHeat
