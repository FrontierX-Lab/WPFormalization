import Papers.WP.Proof.Spectral.Funnel.Energy.ModelCuspObservationK22
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservation.NormalizedObservation

/-! The literal unit-normalized characteristic vector and original scalar
product in (K.20) and (K.22). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w
namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CuspFourier WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Stage1.CuspObservation
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane ENNReal

private theorem depth_four_annulus_constant_pos : 0 < (1/4:ℝ)*(1-Real.exp (-1)) :=
  mul_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))

private theorem normalized_depth_four_observation_eq
    (F : ActualFunnelFamily) (s : Waist) :
    let Γ := actualFunnelGroup s
    let := F.discrete s
    let := F.free s
    let β := actualFunnelEnergy F s
    let w := 2*Real.cosh (s.val/4)
    let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1)
    ∀ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u),
      (∀ p, 0 ≤ (u p).re) →
      ∃ (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A≠⊤),
        let h := normalizedObservationL2 Γ A hA hfin
        ‖h‖=1 ∧
          (inner ℂ (hu.1.2.toLp u) h).re =
            Real.sqrt ((1/4)*(1-Real.exp (-1))) *
              ((∫ p in A,(u p).re ∂ActualPDE.surfaceArea Γ)/(ActualPDE.surfaceArea Γ A).toReal) := by
  dsimp only
  let Γ := actualFunnelGroup s
  let := F.discrete s
  let := F.free s
  let β := actualFunnelEnergy F s
  let k := Real.sqrt (1/4-β)
  let w := 2*Real.cosh (s.val/4)
  let P := firstCuspFrame w
  let A := physicalCuspAnnulus Γ P 4 (4*Real.exp 1)
  let γ : Γ := originalAElement w
  have hw : 2 < w := source_waist_parameter_gt_two s.val s.property
  have hγ := originalA_primitive_parabolic w hw
  have hF :
      WP.Geometry.HyperbolicMargulis.inFrame P γ=
        WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent 1 ∨
      WP.Geometry.HyperbolicMargulis.inFrame P γ=
        -WP.Geometry.HyperbolicModel.Axial.AxisClassification.unipotent 1 :=
    Or.inl (firstCuspFrame_period_one w (by linarith))
  intro u hu hPos
  have hβ := actual_funnel_energy_bounds F s
  have hk : 0 < k := Real.sqrt_pos.mpr (sub_pos.mpr hβ.2)
  have hksq : k^2=1/4-β := Real.sq_sqrt (sub_nonneg.mpr hβ.2.le)
  have hk' : k ≤ 1/2 := by
    apply (sq_le_sq₀ hk.le (by norm_num : 0 ≤ (1:ℝ)/2)).mp
    rw [hksq]
    nlinarith [hβ.1]
  have hu' : ActualPDE.IsEigenSection Γ (1/4-k^2) u := by
    rw [hksq,sub_sub_cancel]
    exact hu
  have hY : 1/(2*Real.sinh (1/4)) < (4:ℝ) := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*Real.sinh (1/4))).mpr
    have hh := Real.self_le_sinh_iff.mpr (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  obtain ⟨hA,hfin,_⟩ := physical_annulus_measure_dictionary Γ γ hγ P hF 4 (4*Real.exp 1) hY
  have hAr := (actual_cusp_quarter_annulus_mean_le Γ γ hγ P hF u k hk hk' hu' hPos).1
  have hAP : 0 < (ActualPDE.surfaceArea Γ A).toReal := by
    rw [hAr]
    exact depth_four_annulus_constant_pos
  have hPosArea : 0 < ActualPDE.surfaceArea Γ A := (ENNReal.toReal_pos_iff.mp hAP).1
  refine ⟨hA,hfin,normalizedObservationL2_norm Γ A hA hfin hPosArea,?_⟩
  let h := normalizedObservationL2 Γ A hA hfin
  change (inner ℂ (hu.1.2.toLp u) h).re = _
  have hSym := inner_re_symm (𝕜:=ℂ) (hu.1.2.toLp u) h
  change (inner ℂ (hu.1.2.toLp u) h).re=(inner ℂ h (hu.1.2.toLp u)).re at hSym
  rw [hSym]
  dsimp only [h,normalizedObservationL2]
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral]
  rw [integral_congr_ae (ae_restrict_of_ae hu.1.2.coeFn_toLp)]
  simp only [RCLike.inner_apply,Complex.conj_ofReal,←Complex.ofReal_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hi : IntegrableOn u A (ActualPDE.surfaceArea Γ) :=
    (integrableOn_Lp_of_measure_ne_top (hu.1.2.toLp u) (by norm_num) hfin).congr
      (ae_restrict_of_ae hu.1.2.coeFn_toLp)
  change RCLike.re (∫ p in A,u p ∂ActualPDE.surfaceArea Γ)*
    (Real.sqrt (ActualPDE.surfaceArea Γ A).toReal)⁻¹=_
  rw [←integral_re hi,←hAr]
  let v : ℝ := ∫ p in A,(u p).re ∂ActualPDE.surfaceArea Γ
  let a := (ActualPDE.surfaceArea Γ A).toReal
  let q := Real.sqrt a
  change v*q⁻¹=q*(v/a)
  have hq : q^2=a := Real.sq_sqrt hAP.le
  have hq₀ : q≠0 := (Real.sqrt_pos.mpr hAP).ne'
  rw [←hq]
  field_simp


variable {Pψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Pψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- Literal source (K.20), with h_s exactly the unit L² characteristic
function of the first physical annulus. -/
theorem actual_model_cusp_observation_L2_K20
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ (s : Waist), 3 ≤ 2*Real.cosh (s.val/4) →
      let Γ := actualFunnelGroup s
      let := F.discrete s
      let := F.free s
      let β := actualFunnelEnergy F s
      let k := Real.sqrt (1/4-β)
      let w := 2*Real.cosh (s.val/4)
      let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1)
      ∃ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
        (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A≠⊤),
        let h := normalizedObservationL2 Γ A hA hfin
        ‖hu.1.2.toLp u‖=1 ∧
        hu.1.2.toLp u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
        (∀ p, (u p).im=0 ∧ 0 < (u p).re) ∧ ‖h‖=1 ∧
          C₀*Real.sqrt (k/(1+s.val))*w^(-C) ≤ (inner ℂ (hu.1.2.toLp u) h).re := by
  obtain ⟨C₀,C,h₀,hC,hK⟩ := actual_model_cusp_observation_K20 D M N F hs hCY
  let d := Real.sqrt ((1/4)*(1-Real.exp (-1)))
  have hd : 0 < d := Real.sqrt_pos.mpr depth_four_annulus_constant_pos
  refine ⟨d*C₀,C,mul_pos hd h₀,hC,?_⟩
  intro s hw
  dsimp only
  obtain ⟨u,hu,hNorm,hEig,hPos,hLower⟩ := hK s hw
  obtain ⟨hA,hfin,hUnit,hObs⟩ := normalized_depth_four_observation_eq F s u hu
    (fun p=>(hPos p).2.le)
  refine ⟨u,hu,hA,hfin,hNorm,hEig,hPos,hUnit,?_⟩
  rw [hObs]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hLower hd.le

/-- Literal source (K.22) on every fixed positive rescaled deficit window,
using the same normalized characteristic and exact complex inner product. -/
theorem actual_model_cusp_observation_deficit_window_L2_K22
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (F : ActualFunnelFamily) (hs : WP.Stable 0 3)
    (hCY : PositiveHyperbolicEigenfunctionHarnack) :
    ∃ j : ℝ, 0 < j ∧ ∀ a b : ℝ, 0 < a → a < b →
      ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 < K ∧
      ∀ (c : ℝ) (s : Waist), 0 < c → c < c₀ →
        let Γ := actualFunnelGroup s
        let := F.discrete s
        let := F.free s
        let β := actualFunnelEnergy F s
        let k := Real.sqrt (1/4-β)
        let w := 2*Real.cosh (s.val/4)
        a ≤ k^2/c^2 → k^2/c^2 ≤ b →
          let A := physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1)
          ∃ (u : ActualPDE.Surface Γ→ℂ) (hu : ActualPDE.IsEigenSection Γ β u)
            (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea Γ A≠⊤),
            let h := normalizedObservationL2 Γ A hA hfin
            ‖hu.1.2.toLp u‖=1 ∧
            hu.1.2.toLp u∈PartialSpectral.eigenspace (ActualOperator.laplacian Γ (F.graph s)) β ∧
            (∀ p, (u p).im=0 ∧ 0 < (u p).re) ∧ ‖h‖=1 ∧
              K*c^j ≤ (inner ℂ (hu.1.2.toLp u) h).re := by
  obtain ⟨j,hj,hK⟩ := actual_model_cusp_observation_deficit_window_K22 D M N F hs hCY
  let d := Real.sqrt ((1/4)*(1-Real.exp (-1)))
  have hd : 0 < d := Real.sqrt_pos.mpr depth_four_annulus_constant_pos
  refine ⟨j,hj,?_⟩
  intro a b ha hab
  obtain ⟨c₀,K,hc₀,hK₀,hObs⟩ := hK a b ha hab
  refine ⟨c₀,d*K,hc₀,mul_pos hd hK₀,?_⟩
  intro c s hc hsmall
  dsimp only
  intro hLower hUpper
  obtain ⟨u,hu,hNorm,hEig,hPos,hBound⟩ := hObs c s hc hsmall hLower hUpper
  obtain ⟨hA,hfin,hUnit,hEq⟩ := normalized_depth_four_observation_eq F s u hu
    (fun p=>(hPos p).2.le)
  refine ⟨u,hu,hA,hfin,hNorm,hEig,hPos,hUnit,?_⟩
  rw [hEq]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBound hd.le

end WP.V5.Spectral.FunnelModes
