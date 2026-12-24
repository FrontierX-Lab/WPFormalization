import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalSelbergGaussianLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalRealHeatCasts
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalLabelledCuspGeometry
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualSelbergHeatRealReduction

/-! The real Gaussian finite-part identity on the identical original
surface, in the literal spectral and geometric complex definitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.OrbitalGaussian WP.Task2.CoefficientsWindows
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.CriticalScattering
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "Q" => ActualPDE.Surface D
local notation "μ" => ActualPDE.surfaceArea D

private theorem labelled_original_positive_real_selberg_heat
    (hG : GraphSingleValued (closedDifferentialGraph D)) (hArea : μ univ≠⊤)
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C.atlas E)
    (t : ℝ) (ht : 0<t) :
    Integrable (fun x : ℝ => Complex.exp (-(t:ℂ)*(x:ℂ))) (pointSpectralMeasure (laplacian D hG)) ∧
    Integrable (fun r : ℝ => Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*
      actualScatteringLogDerivativeDensity D C.atlas E r) ∧
    regularizedSpectralHeat D C.atlas E hG (t:ℂ)=
      (Measure.real μ univ:ℂ)*hyperbolicPlaneHeatDensity (t:ℂ)+
      actualHeatOrbitalTail D (fun _ => 0) (t:ℂ) := by
  obtain ⟨hI,hReal⟩ := original_labelled_selberg_positive_real C hG hArea E hE t ht
  let ν := pointSpectralMeasure (laplacian D hG)
  let G (r : ℝ) := Real.exp (-t*((1/4:ℝ)+r^2))
  let ρ := actualScatteringLogDerivativeDensity D C.atlas E
  let W (r : ℝ) := (ρ r).re
  let Φ₀ := (scatteringMatrix D C.atlas E (1/2)).trace
  have hCount : C.atlas.count=n := by simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  have hρ (r : ℝ) : (W r:ℂ)=ρ r := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      exact (actual_scattering_ratio_real D C.atlas E hE hArea r).symm
  have hT : (Φ₀.re:ℂ)=Φ₀ := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      have h (i : Fin C.atlas.count) : (scatteringMatrix D C.atlas E (1/2) i i).im=0 :=
        (RCLike.conj_eq_iff_im (K := ℂ)).mp
          (original_scattering_threshold_conj D C.atlas i hG E hE hArea i)
      change (0:ℝ)=(∑ i,scatteringMatrix D C.atlas E (1/2) i i).im
      rw [Complex.im_sum]
      simp only [h,Finset.sum_const_zero]
  have hGI (r : ℝ) : Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*ρ r=(G r*W r:ℝ) := by
    rw [original_real_critical_gaussian,←hρ]
    exact (Complex.ofReal_mul _ _).symm
  refine ⟨actual_full_point_heat_integrable D hG hArea (t:ℂ) (by simpa using ht),
    hI.ofReal.congr (ae_of_all _ fun r => (hGI r).symm),?_⟩
  have hReadPoint : (∫ x : ℝ,Complex.exp (-(t:ℂ)*(x:ℂ)) ∂ν)=((∫ x,Real.exp (-t*x) ∂ν):ℝ) := by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Complex.exp (-(t:ℂ)*(x:ℂ))=Real.exp (-t*x)
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring
  have hReadScattering : (∫ r : ℝ,Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*ρ r)=((∫ r,G r*W r):ℝ) := by
    rw [←integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ hGI)
  let Ψ (r : ℝ) := (((deriv Complex.Gamma (1+(r:ℂ)*Complex.I) /
    Complex.Gamma (1+(r:ℂ)*Complex.I)).re+Real.log 2):ℝ)
  have hReadDigamma : (∫ r : ℝ,Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*(Ψ r:ℂ))=
      ((∫ r,G r*originalDigammaWeight r):ℝ) := by
    rw [←integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      change Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*(Ψ r:ℂ)=(G r*originalDigammaWeight r:ℝ)
      rw [original_real_critical_gaussian,Complex.ofReal_mul]
      congr 2
      simp [Ψ,originalDigammaWeight,Complex.digamma,logDeriv,mul_comm]
  have hQuarter : Complex.exp (-(t:ℂ)/4)=(Real.exp (-t/4):ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast <;> ring
  have hOrbital := original_primitive_heat_positive_real D hArea t ht
  unfold regularizedSpectralHeat
  change (∫ x : ℝ,Complex.exp (-(t:ℂ)*(x:ℂ)) ∂ν)-
      (1/(4*(Real.pi:ℂ)))*(∫ r : ℝ,Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*ρ r)+
      ((C.atlas.count:ℂ)/(2*(Real.pi:ℂ)))*(∫ r : ℝ,Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*(Ψ r:ℂ))-
      (((C.atlas.count:ℂ)-Φ₀)/4)*Complex.exp (-(t:ℂ)/4)=_
  rw [hReadPoint,hReadScattering,hReadDigamma,hQuarter,←hT,hCount,
    original_plane_heat_positive_real,←hOrbital]
  have hc := congrArg Complex.ofReal hReal
  dsimp only [G,W,ρ,Φ₀,ν] at *
  push_cast at hc ⊢
  simpa only [div_mul_eq_mul_div,mul_assoc] using hc

/-- Exact positive-real original heat identity for every literal freely
acting matrix surface and its prescribed original width-one cusp atlas. -/
theorem actual_selberg_positive_real_identity
    (D₀ : Subgroup SL(2,ℝ)) [DiscreteTopology D₀] [IsCancelSMul D₀ ℍ]
    (C : Cusps.CuspAtlas D₀) (E : Fin C.count→ℂ→ActualPDE.Surface D₀→ℂ)
    (hG : GraphSingleValued (closedDifferentialGraph D₀))
    (hE : EisensteinIdentification D₀ C E) (hArea : OrbitSurface.area D₀ univ≠⊤)
    (t : ℝ) (ht : 0<t) :
    Integrable (fun x : ℝ => Complex.exp (-(t:ℂ)*(x:ℂ))) (pointSpectralMeasure (laplacian D₀ hG)) ∧
    Integrable (fun r : ℝ => Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*
      actualScatteringLogDerivativeDensity D₀ C E r) ∧
    regularizedSpectralHeat D₀ C E hG (t:ℂ)=
      ((OrbitSurface.area D₀).real univ:ℂ)*hyperbolicPlaneHeatDensity (t:ℂ)+
      actualHeatOrbitalTail D₀ (fun _ => 0) (t:ℂ) := by
  obtain ⟨Γ,A,h,hA⟩ := exists_original_labelled_cusp_geometry D₀ C
  let Atlas := Σ H : Subgroup SL(2,ℝ), Cusps.CuspAtlas H
  let Goal (S : Atlas) : Prop :=
    ∀ [DiscreteTopology S.1] [IsCancelSMul S.1 ℍ]
      (F : Fin S.2.count→ℂ→ActualPDE.Surface S.1→ℂ)
      (H : GraphSingleValued (closedDifferentialGraph S.1)),
      EisensteinIdentification S.1 S.2 F → OrbitSurface.area S.1 univ≠⊤ →
      Integrable (fun x : ℝ => Complex.exp (-(t:ℂ)*(x:ℂ))) (pointSpectralMeasure (laplacian S.1 H)) ∧
      Integrable (fun r : ℝ => Complex.exp (-(t:ℂ)*((1/4:ℂ)+(r:ℂ)^2))*
        actualScatteringLogDerivativeDensity S.1 S.2 F r) ∧
      regularizedSpectralHeat S.1 S.2 F H (t:ℂ)=
        ((OrbitSurface.area S.1).real univ:ℂ)*hyperbolicPlaneHeatDensity (t:ℂ)+
        actualHeatOrbitalTail S.1 (fun _ => 0) (t:ℂ)
  have hBundle : (⟨A.lift.group,A.atlas⟩:Atlas)=⟨D₀,C⟩ := by
    refine Sigma.ext h ?_
    exact (cast_heq (congrArg Cusps.CuspAtlas h) A.atlas).symm.trans (heq_of_eq hA)
  have hKnown : Goal ⟨A.lift.group,A.atlas⟩ := by
    intro _ _ F H hF hArea'
    exact labelled_original_positive_real_selberg_heat A H hArea' F hF t ht
  have hGoal : Goal ⟨D₀,C⟩ := (congrArg Goal hBundle).mp hKnown
  exact hGoal E hG hE hArea

end WP.V5.Stage1.RegularizedHeat
