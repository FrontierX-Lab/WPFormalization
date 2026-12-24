import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OldWPCutoffArea
import Papers.WP.Proof.Geometry.CuspOpeningLipschitzTileEnergy
import Papers.WP.Proof.Geometry.CuspOpeningRetainedWedge

/-! Measurable energy density of the same old finite WP trial. Positive
rational increments give the actual a.e. weak derivatives on the original
upper plane, independently of the coherent lift and the tree coordinates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.Common
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)

private def oldTrialStep (n : ℕ) : ℝ := 1/((n:ℝ)+1)

private theorem old_trial_step_pos (n : ℕ) : 0 < oldTrialStep n := by
  unfold oldTrialStep
  positivity

private def oldTrialStepY (n : ℕ) (z : ℍ) : ℍ :=
  openingRailPoint z.re (z.im+oldTrialStep n) (add_pos z.im_pos (old_trial_step_pos n))

private theorem continuous_old_trial_step_y (n : ℕ) : Continuous (oldTrialStepY n) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have h : (fun z : ℍ => ((oldTrialStepY n z : ℍ):ℂ)) =
      (fun z : ℍ => (z:ℂ)+(oldTrialStep n:ℂ)*Complex.I) := by
    funext z
    apply Complex.ext <;> simp [oldTrialStepY,openingRailPoint,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.mul_im]
  change Continuous (fun z : ℍ => ((oldTrialStepY n z : ℍ):ℂ))
  rw [h]
  exact UpperHalfPlane.continuous_coe.add continuous_const

private theorem continuous_old_trial_step_x (n : ℕ) : Continuous (fun z : ℍ => oldTrialStep n +ᵥ z) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun z : ℍ => ((oldTrialStep n +ᵥ z : ℍ):ℂ))
  simp only [UpperHalfPlane.coe_vadd]
  exact continuous_const.add UpperHalfPlane.continuous_coe

private def oldTrialDifferenceEnergy (n : ℕ) (f : C(ℍ,ℝ)) (z : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (z.im^2 *
    (((f (oldTrialStep n +ᵥ z)-f z)/oldTrialStep n)^2 +
      ((f (oldTrialStepY n z)-f z)/oldTrialStep n)^2))

/-- A Borel coordinate readout of the squared hyperbolic slope of a
continuous old trial. For Lipschitz trials it is the original weak
line-derivative density at almost every point. -/
def oldTrialEnergyDensity (p : C(ℍ,ℝ) × ℍ) : ℝ≥0∞ :=
  limsup (fun n => oldTrialDifferenceEnergy n p.1 p.2) atTop

theorem measurable_old_trial_energy_density :
    let _ : MeasurableSpace C(ℍ,ℝ) := borel _
    Measurable oldTrialEnergyDensity := by
  let _ : MeasurableSpace C(ℍ,ℝ) := borel _
  let _ : BorelSpace C(ℍ,ℝ) := ⟨rfl⟩
  apply Measurable.limsup
  intro n
  have hEval : Measurable (fun p : C(ℍ,ℝ) × ℍ => p.1 p.2) := continuous_eval.measurable
  have hx : Measurable (fun p : C(ℍ,ℝ) × ℍ => p.1 (oldTrialStep n +ᵥ p.2)) :=
    hEval.comp (measurable_fst.prodMk ((continuous_old_trial_step_x n).measurable.comp measurable_snd))
  have hy : Measurable (fun p : C(ℍ,ℝ) × ℍ => p.1 (oldTrialStepY n p.2)) :=
    hEval.comp (measurable_fst.prodMk ((continuous_old_trial_step_y n).measurable.comp measurable_snd))
  exact (((UpperHalfPlane.continuous_im.measurable.comp measurable_snd).pow_const 2).mul
    (((hx.sub hEval).div_const _).pow_const 2 |>.add (((hy.sub hEval).div_const _).pow_const 2))).ennreal_ofReal

/-- The same finite angle code and continuous trial jointly give the
Dirichlet integral of the Borel density on the exact physical section. -/
def oldTreeTrialEnergy (o : ℍ) (p : StrictFiniteTree 0 × C(ℍ,ℝ)) : ℝ≥0∞ :=
  ∫⁻ z in {z | (p.1,z) ∈ oldTreeDirichlet o}, oldTrialEnergyDensity (p.2,z)

theorem measurable_old_tree_trial_energy (o : ℍ) :
    let _ : MeasurableSpace C(ℍ,ℝ) := borel _
    Measurable (oldTreeTrialEnergy o) := by
  let _ : MeasurableSpace C(ℍ,ℝ) := borel _
  let S : Set ((StrictFiniteTree 0 × C(ℍ,ℝ)) × ℍ) :=
    {q | (q.1.1,q.2) ∈ oldTreeDirichlet o}
  have hS : MeasurableSet S := (measurableSet_old_tree_dirichlet o).preimage
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hD : Measurable (fun q : (StrictFiniteTree 0 × C(ℍ,ℝ)) × ℍ =>
      oldTrialEnergyDensity (q.1.2,q.2)) :=
    measurable_old_trial_energy_density.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  convert (hD.indicator hS).lintegral_prod_right' (ν := (volume : Measure ℍ)) using 1
  funext p
  exact (lintegral_indicator (measurable_prodMk_left hS) _).symm

private theorem tendsto_old_trial_step_punctured :
    Tendsto oldTrialStep atTop (𝓝[≠] (0:ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => (old_trial_step_pos n).ne'⟩

private theorem old_trial_directional_limit (F : Plane → ℝ) (p v : Plane)
    (hF : DifferentiableAt ℝ F p) :
    Tendsto (fun n => (F (p+oldTrialStep n • v)-F p)/oldTrialStep n)
      atTop (𝓝 (lineDeriv ℝ F p v)) := by
  have hL := hF.hasFDerivAt.hasLineDerivAt v
  change HasDerivAt (fun t : ℝ => F (p+t • v)) (fderiv ℝ F p v) 0 at hL
  have h := hL.tendsto_slope_zero.comp tendsto_old_trial_step_punctured
  have h' : Tendsto (fun n => (oldTrialStep n)⁻¹ •
      (F (p+oldTrialStep n • v)-F p)) atTop (𝓝 (fderiv ℝ F p v)) := by
    simpa [Function.comp_def] using h
  simpa only [smul_eq_mul,div_eq_inv_mul,hF.lineDeriv_eq_fderiv] using h'

/-- On the actual quotient, the common Borel difference quotients recover
the physical energy density wherever the lifted trial is differentiable. -/
theorem opening_lift_trial_energy_density_ae (Γ : Subgroup SL(2,ℝ))
    (φ : OrbitSurface Γ → ℝ) (hφ : Continuous φ)
    (hDiff : ∀ᵐ p ∂volume, p ∈ upperPlane → DifferentiableAt ℝ (originalRealLift Γ φ) p) :
    let f : C(ℍ,ℝ) := ⟨φ ∘ OrbitSurface.projection Γ,
      hφ.comp (OrbitSurface.continuous_projection Γ)⟩
    ∀ᵐ z : ℍ ∂volume,
      oldTrialEnergyDensity (f,z) = openingLineEnergyDensity (originalRealLift Γ φ) z := by
  let f : C(ℍ,ℝ) := ⟨φ ∘ OrbitSurface.projection Γ,
    hφ.comp (OrbitSurface.continuous_projection Γ)⟩
  let F := originalRealLift Γ φ
  have hEval (z : ℍ) : F (z.re,z.im) = f z := old_opening_plane_lift_projection Γ φ z
  change ∀ᵐ z : ℍ ∂volume, oldTrialEnergyDensity (f,z) = openingLineEnergyDensity F z
  filter_upwards [upperHalfPlane_ae_of_plane_ae hDiff]
    with z hz
  let p : Plane := (z.re,z.im)
  have hDiff : DifferentiableAt ℝ F p := hz z.im_pos
  have hX : Tendsto (fun n => (f (oldTrialStep n +ᵥ z)-f z)/oldTrialStep n)
      atTop (𝓝 (lineDeriv ℝ F p (1,0))) := by
    convert old_trial_directional_limit F p (1,0) hDiff using 1
    funext n
    rw [←hEval,←hEval]
    congr 2
    simp [p,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,add_comm]
  have hY : Tendsto (fun n => (f (oldTrialStepY n z)-f z)/oldTrialStep n)
      atTop (𝓝 (lineDeriv ℝ F p (0,1))) := by
    convert old_trial_directional_limit F p (0,1) hDiff using 1
    funext n
    rw [←hEval,←hEval]
    congr 2
    simp [p,oldTrialStepY,openingRailPoint]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((hX.pow 2).add (hY.pow 2) |>.const_mul (z.im^2))
  have hLimit : Tendsto (fun n => oldTrialDifferenceEnergy n f z) atTop _ := h
  refine hLimit.limsup_eq.trans ?_
  simp only [openingLineEnergyDensity,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

/-- The same readout on an original globally Lipschitz old quotient trial. -/
theorem old_trial_energy_density_ae (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (φ : OrbitSurface Γ → ℝ) {M : NNReal} (hφ : LipschitzWith M φ) :
    let f : C(ℍ,ℝ) := ⟨φ ∘ OrbitSurface.projection Γ,
      hφ.continuous.comp (OrbitSurface.continuous_projection Γ)⟩
    ∀ᵐ z : ℍ ∂volume,
      oldTrialEnergyDensity (f,z) = openingLineEnergyDensity (originalRealLift Γ φ) z :=
  opening_lift_trial_energy_density_ae Γ φ hφ.continuous
    (old_opening_plane_lift_ae_differentiableAt Γ hφ)

private theorem old_trial_invariant_dirichlet_integral (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) (f : ℍ → ℝ≥0∞)
    (hInv : ∀ γ : Γ, ∀ᵐ z ∂volume, f (γ • z) = f z) :
    (∫⁻ z in dirichletCell Γ o, f z) = ∫⁻ z in OrbitSurface.fundamentalDomain Γ, f z := by
  let g (z : ℍ) := ⨆ γ : Γ, f (γ • z)
  have hSame : g =ᵐ[volume] f := by
    filter_upwards [ae_all_iff.mpr hInv] with z hz
    change (⨆ γ : Γ, f (γ • z)) = f z
    simp only [hz,iSup_const]
  have hg (γ : Γ) (z : ℍ) : g (γ • z) = g z := by
    change (⨆ a : Γ, f (a • (γ • z))) = ⨆ a : Γ, f (a • z)
    simp only [←mul_smul]
    exact (Equiv.mulRight γ).iSup_comp (g := fun a : Γ => f (a • z))
  calc
    _ = ∫⁻ z in dirichletCell Γ o, g z := lintegral_congr_ae (ae_restrict_of_ae hSame.symm)
    _ = ∫⁻ z in OrbitSurface.fundamentalDomain Γ, g z :=
      (isFundamentalDomain_dirichletCell Γ o).setLIntegral_eq (OrbitSurface.isFundamentalDomain Γ) g hg
    _ = _ := lintegral_congr_ae (ae_restrict_of_ae hSame)

/-- The Borel difference quotient integral on a genuine Dirichlet cell
is the physical weak energy for a locally Lipschitz lifted quotient trial. -/
theorem opening_lift_trial_energy_dirichlet (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) (φ : OrbitSurface Γ → ℝ)
    (hφ : Continuous φ) (hLip : LocallyLipschitzOn upperPlane (originalRealLift Γ φ)) :
    let f : C(ℍ,ℝ) := ⟨φ ∘ OrbitSurface.projection Γ,
      hφ.comp (OrbitSurface.continuous_projection Γ)⟩
    (∫⁻ z in dirichletCell Γ o, oldTrialEnergyDensity (f,z)) =
      weakEnergy Γ (fun q => (φ q:ℂ)) := by
  let f : C(ℍ,ℝ) := ⟨φ ∘ OrbitSurface.projection Γ,
    hφ.comp (OrbitSurface.continuous_projection Γ)⟩
  let u := originalRealLift Γ φ
  have hUp : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hDiff := ae_differentiableAt_of_locallyLipschitzOn_open hUp hLip
  have hGrad : IsWeakGradient Γ (fun q => (φ q:ℂ))
      (fun p => ((lineDeriv ℝ u p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ u p (0,1):ℝ):ℂ)) :=
    weakGradientOn_congr_function hUp.measurableSet
      (old_opening_plane_lift_eq_weak_planeLift Γ φ)
      (weakGradientOn_of_locallyLipschitzOn hUp hLip)
  have hInv (γ : Γ) (z : ℍ) : u ((γ • z).re,(γ • z).im) = u (z.re,z.im) := by
    simp only [u,old_opening_plane_lift_projection,OrbitSurface.projection_smul]
  have hEnergyInv := opening_line_energy_density_deck_invariant Γ u hInv hDiff
  change (∫⁻ z in dirichletCell Γ o, oldTrialEnergyDensity (f,z)) =
    weakEnergy Γ (fun q => (φ q:ℂ))
  calc
    _ = ∫⁻ z in dirichletCell Γ o, openingLineEnergyDensity u z :=
      lintegral_congr_ae (ae_restrict_of_ae (opening_lift_trial_energy_density_ae Γ φ hφ hDiff))
    _ = ∫⁻ z in OrbitSurface.fundamentalDomain Γ, openingLineEnergyDensity u z :=
      old_trial_invariant_dirichlet_integral Γ o _ hEnergyInv
    _ = _ := (weakEnergy_eq_gradientEnergy Γ hGrad).symm

/-- The joint Borel integral is precisely the original weak energy of
each real hyperbolic Lipschitz trial, on the very same old quotient. -/
theorem old_tree_trial_energy_readout (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (o : ℍ) :
    let R := F.realize t
    let Γ := R.cusps.lift.group
    letI := R.cusps.discrete
    letI := R.cusps.free
    ∀ (φ : OrbitSurface Γ → ℝ) (M : NNReal) (hφ : LipschitzWith M φ),
      oldTreeTrialEnergy o (t, ⟨φ ∘ OrbitSurface.projection Γ,
        hφ.continuous.comp (OrbitSurface.continuous_projection Γ)⟩) =
      weakEnergy Γ (fun q => (φ q:ℂ)) := by
  let R := F.realize t
  let Γ := R.cusps.lift.group
  let _ := R.cusps.discrete
  let _ := R.cusps.free
  change ∀ (φ : OrbitSurface Γ → ℝ) (M : NNReal) (hφ : LipschitzWith M φ),
    oldTreeTrialEnergy o (t, ⟨φ ∘ OrbitSurface.projection Γ,
      hφ.continuous.comp (OrbitSurface.continuous_projection Γ)⟩) =
    weakEnergy Γ (fun q => (φ q:ℂ))
  intro φ M hφ
  let f : C(ℍ,ℝ) := ⟨φ ∘ OrbitSurface.projection Γ,
    hφ.continuous.comp (OrbitSurface.continuous_projection Γ)⟩
  let u := originalRealLift Γ φ
  change (∫⁻ z in Prod.mk t ⁻¹' oldTreeDirichlet o, oldTrialEnergyDensity (f,z)) =
    weakEnergy Γ (fun q => (φ q:ℂ))
  rw [old_tree_dirichlet_section F t o]
  have hGrad := old_opening_plane_lift_weak_gradient Γ hφ
  have hInvar (γ : Γ) (z : ℍ) : u ((γ • z).re,(γ • z).im) = u (z.re,z.im) := by
    simp only [u,old_opening_plane_lift_projection,OrbitSurface.projection_smul]
  have hInvarEnergy := opening_line_energy_density_deck_invariant Γ u hInvar
    (old_opening_plane_lift_ae_differentiableAt Γ hφ)
  calc
    _ = ∫⁻ z in dirichletCell Γ o, openingLineEnergyDensity u z :=
      lintegral_congr_ae (ae_restrict_of_ae (old_trial_energy_density_ae Γ φ hφ))
    _ = ∫⁻ z in OrbitSurface.fundamentalDomain Γ, openingLineEnergyDensity u z :=
      old_trial_invariant_dirichlet_integral Γ o _ hInvarEnergy
    _ = _ := (weakEnergy_eq_gradientEnergy Γ hGrad).symm

end WP.V5.CuspOpening
