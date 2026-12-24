import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ParametricCuspModes
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightZeroMeanAtlas
import Papers.WP.Proof.Spectral.EisensteinResidue.PhysicalCuspForcePairing

/-! At real energy, a zero-tail graph eigenvector annihilates the actual
compact cusp forces, including at the repeated indicial root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set MeasureTheory
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal ContDiff InnerProductSpace BigOperators
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinResidue
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

private theorem original_zero_angular_means_of_eigen_tail (u : Q → ℂ) (s : ℂ)
    (hu : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hPDE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      (s * (1 - s)) * u (OrbitSurface.projection Γ z))
    (Y : ℝ) (hY : 0 < Y) (hTail : HasZeroTailMeans C Y⁻¹ u)
    (i : Fin C.count) (y : ℝ) (hy : 0 < y) :
    (∫ t, Cusps.pullback C u i t y ∂Cusps.horocycleMeasure) = 0 := by
  let f := actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0
  obtain ⟨hf,hf',hE⟩ := actual_complex_log_cusp_fourier_equation Γ C u i Y hY
    (s * (1 - s)) hu hPDE 0
  change Differentiable ℝ f at hf
  change Differentiable ℝ (deriv f) at hf'
  have hOde (r : ℝ) : deriv (deriv f) r - deriv f r = -(s * (1 - s)) * f r := by
    simpa only [f, Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
      Complex.ofReal_zero, zero_sub, smul_eq_mul] using hE r
  let m (x : ℝ) := f (Real.log (x / Y))
  have hmEq (x : ℝ) (hx : 0 < x) :
      (∫ t, Cusps.pullback C u i t x ∂Cusps.horocycleMeasure) = m x := by
    have hParam : Y * Real.exp (Real.log (x / Y)) = x := by
      rw [Real.exp_log (div_pos hx hY), mul_div_cancel₀ _ hY.ne']
    simpa only [m, f, hParam] using
      original_horocycle_integral_eq_log_mode Γ C u i hY (Real.log (x / Y))
  have hAt := hTail i
  rw [inv_inv] at hAt
  have hAe : m =ᵐ[(volume : Measure ℝ).restrict (Ioi Y)] (fun _ => 0) := by
    have hSub : Ioi Y ⊆ Ici Y := Ioi_subset_Ici_self
    have hTail' := ae_restrict_of_ae_restrict_of_subset hSub hAt
    have hMem : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi Y), x ∈ Ioi Y :=
      ae_restrict_mem measurableSet_Ioi
    filter_upwards [hTail', hMem] with x hx hXY
    exact (hmEq x (hY.trans hXY)).symm.trans hx.2
  have hCont : ContinuousOn m (Ioi Y) := by
    have hArg : ContinuousOn (fun x : ℝ => x / Y) (Ioi Y) := by fun_prop
    exact hf.continuous.comp_continuousOn (hArg.log (fun x hx =>
      (div_pos (hY.trans hx) hY).ne'))
  have hZero := MeasureTheory.Measure.eqOn_open_of_ae_eq hAe isOpen_Ioi hCont continuousOn_const
  have hF (r : ℝ) (hr : 0 < r) : f r = 0 := by
    have hx : Y < Y * Real.exp r := by
      have h := Real.one_lt_exp_iff.mpr hr
      nlinarith
    have h := hZero hx
    dsimp only [m] at h
    rw [mul_comm Y, mul_div_cancel_right₀ _ hY.ne', Real.log_exp] at h
    exact h
  exact (hmEq y hy).trans
    (complex_constant_mode_zero_of_open_tail s f hf hf' hOde hF (Real.log (y / Y)))

set_option maxHeartbeats 4100000 in
-- The ambient eigenvector and its physical representative carry distinct L² proofs.
theorem actual_critical_zero_mean_eigenvector_pairs_zero
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    (s : ℂ) (hs : s.re = 1 / 2)
    {Y : ℝ} (hY : 0 < Y) (hDeep : 1 / (2 * Real.sinh (1 / 4)) < Y)
    (w : V) (hw : w ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hEig : (w, (s * (1 - s)) • w) ∈ (laplacian Γ hG).graph)
    (i : Fin C.count) (z : ℂ) {T : ℝ} (hT : C.height i < T)
    (F : V) (hF : (F : Q → ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i z T) :
    ⟪w,F⟫_ℂ = 0 := by
  let A := laplacian Γ hG
  let e := s * (1 - s)
  have hIm : e.im = 0 := by
    simp only [e, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_im,
      Complex.one_re, zero_sub, hs]
    ring
  have he : (e.re : ℂ) = e := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simpa only [Complex.ofReal_im] using hIm.symm
  obtain ⟨v,hv₁,hv₂⟩ := A.mem_graph_iff.mp hEig
  have hSpace : w ∈ eigenspace A e.re := by
    refine ⟨v, ?_, hv₁⟩
    change v ∈ LinearMap.ker (A.toFun - (e.re : ℂ) • A.domain.subtype)
    rw [LinearMap.mem_ker]
    change A v - (e.re : ℂ) • (v : V) = 0
    rw [hv₂, hv₁, he, sub_self]
  rw [← SetLike.mem_coe, eigenspace_carrier_eq_pde Γ hG] at hSpace
  obtain ⟨u,hu,huClass⟩ := hSpace
  have hPDE (p : ℍ) : ActualPDE.positiveHyperbolicExpression Γ u p =
      e * u (OrbitSurface.projection Γ p) := he ▸ hu.2 p
  have hDeep' : 1 / (2 * Real.sinh (1 / 4)) < (Y⁻¹)⁻¹ := by
    simpa only [inv_inv] using hDeep
  have hTail : HasZeroTailMeans C Y⁻¹ u :=
    (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' u hu.1.2).mp
      (by simpa only [inv_inv, huClass] using hw)
  have ha : u =ᵐ[μ] (w : Q → ℂ) := huClass ▸ hu.1.2.coeFn_toLp.symm
  have hC : Continuous u := continuous_of_zeroExtendedLift_continuousOn Γ hu.1.1.continuousOn
  have hMeans (y : ℝ) (hy : y ∈ Icc T (T + 1)) :
      (∫ t in Icc (0 : ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t
        ⟨y, (C.height_pos i).trans (hT.trans_le hy.1)⟩)) = 0 := by
    have hy' : 0 < y := (C.height_pos i).trans (hT.trans_le hy.1)
    have h := original_zero_angular_means_of_eigen_tail Γ C u s (hu.1.1.of_le (by simp))
      hPDE Y hY hTail i y hy'
    simpa only [Cusps.pullback, Cusps.horocycleMeasure, dite_eq_left hy'] using h
  rw [original_physical_cusp_force_inner_band_mean Γ C i z hT w F u hC ha hF 0 hMeans]
  simp

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
