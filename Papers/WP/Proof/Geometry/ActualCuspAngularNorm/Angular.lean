import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.ScalarNN
import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.Functions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspTrace WP.V5.Spectral.CuspRadialEnergy
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ:Subgroup SL(2,ℝ)) (f:ActualPDE.Surface Γ→ℂ)

lemma annulus_positive_height (b:ℝ) (hb:0<b) (u:ℝ) (hu:annulusStart b≤u):
    0<1/b+u:=by
  have ha:1/b+annulusStart b=1/(2*b):=by unfold annulusStart;field_simp;ring
  have hp:0<1/(2*b):=by positivity
  linarith

/-- Actual physical period-one angular Hardy/annulus inequality. Both
real components, all angular points and the complete infinite tail remain.
No slice-integrability, trace or norm inequality is an input. -/
theorem actual_angular_mass_control (P:SL(2,ℝ)) (b:ℝ) (hb:0<b)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    (∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ),
      ENNReal.ofReal (b^2*‖physicalFunction Γ f P (1/b) p‖^2/(1+b*p.2)^2)) ≤
    8*(∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioc (annulusStart b) 0,
      ENNReal.ofReal (b^2*‖physicalFunction Γ f P (1/b) p‖^2/(1+b*p.2)^2))+
    (∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioc (annulusStart b) 0,
      ENNReal.ofReal (‖positiveRadial Γ f P (1/b) p‖^2))+
    8*(∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ),
      ENNReal.ofReal (‖positiveRadial Γ f P (1/b) p‖^2)):=by
  let M:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal
    (b^2*‖physicalFunction Γ f P (1/b) p‖^2/(1+b*p.2)^2)
  let E:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖positiveRadial Γ f P (1/b) p‖^2)
  have hM:Measurable M:=by
    have hF:=physicalFunction_measurable Γ f P (1/b) hf
    dsimp [M];fun_prop
  have hE:Measurable E:=by
    have hD:=positiveRadial_measurable Γ f P (1/b) hf
    dsimp [E];fun_prop
  have hbound:∀theta:ℝ,
      (∫⁻u in Ioi (0:ℝ),M (theta,u)) ≤
      8*(∫⁻u in Ioc (annulusStart b) 0,M (theta,u))+
      (∫⁻u in Ioc (annulusStart b) 0,E (theta,u))+
      8*(∫⁻u in Ioi (0:ℝ),E (theta,u)):=by
    intro theta
    apply cusp_tail_nn_mass_control b hb
      (fun u=>physicalFunction Γ f P (1/b) (theta,u))
      (fun u=>positiveRadial Γ f P (1/b) (theta,u))
    · intro u hu
      rw [positiveRadial_eq Γ f P (1/b) (theta,u) (annulus_positive_height b hb u hu)]
      exact actual_radial_hasDerivAt Γ f P (1/b) theta u (annulus_positive_height b hb u hu) hf
    · have hc:ContinuousOn (fun u:ℝ=>radialDerivative Γ f P (1/b) (theta,u))
          (Ici (annulusStart b)):=
        (radialDerivative_continuousOn Γ f P (1/b) hf).comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun u hu=>annulus_positive_height b hb u hu)
      apply hc.congr
      intro u hu
      exact positiveRadial_eq Γ f P (1/b) (theta,u) (annulus_positive_height b hb u hu)
  have hMA:Measurable (fun theta:ℝ=>∫⁻u in Ioc (annulusStart b) 0,M (theta,u)):=
    hM.lintegral_prod_right'
  have hEA:Measurable (fun theta:ℝ=>∫⁻u in Ioc (annulusStart b) 0,E (theta,u)):=
    hE.lintegral_prod_right'
  have hET:Measurable (fun theta:ℝ=>∫⁻u in Ioi (0:ℝ),E (theta,u)):=
    hE.lintegral_prod_right'
  have hh:=(lintegral_mono hbound (μ:=volume.restrict (Ico (0:ℝ) 1)))
  have hdistribute : (∫⁻theta in Ico (0:ℝ) 1,
      8*(∫⁻u in Ioc (annulusStart b) 0,M (theta,u))+
      (∫⁻u in Ioc (annulusStart b) 0,E (theta,u))+
      8*(∫⁻u in Ioi (0:ℝ),E (theta,u))) =
      8*(∫⁻theta in Ico (0:ℝ) 1,∫⁻u in Ioc (annulusStart b) 0,M (theta,u))+
      (∫⁻theta in Ico (0:ℝ) 1,∫⁻u in Ioc (annulusStart b) 0,E (theta,u))+
      8*(∫⁻theta in Ico (0:ℝ) 1,∫⁻u in Ioi (0:ℝ),E (theta,u)) := by
    have hd1 := lintegral_add_left (μ:=volume.restrict (Ico (0:ℝ) 1))
      ((hMA.const_mul 8).add hEA) (fun theta=>8*∫⁻u in Ioi (0:ℝ),E (theta,u))
    dsimp only [Pi.add_apply] at hd1
    rw [hd1]
    have hd2 := lintegral_add_left (μ:=volume.restrict (Ico (0:ℝ) 1))
      (hMA.const_mul 8) (fun theta=>∫⁻u in Ioc (annulusStart b) 0,E (theta,u))
    rw [hd2,lintegral_const_mul 8 hMA,lintegral_const_mul 8 hET]
  rw [hdistribute] at hh
  change (∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ),M p) ≤
    8*(∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioc (annulusStart b) 0,M p)+
    (∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioc (annulusStart b) 0,E p)+
    8*(∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ),E p)
  simp_rw [Measure.volume_eq_prod ℝ ℝ]
  rw [setLIntegral_prod (μ:=volume) (ν:=volume) M hM.aemeasurable,
    setLIntegral_prod (μ:=volume) (ν:=volume) M hM.aemeasurable,
    setLIntegral_prod (μ:=volume) (ν:=volume) E hE.aemeasurable,
    setLIntegral_prod (μ:=volume) (ν:=volume) E hE.aemeasurable]
  exact hh

end WP.V5.Spectral.CuspAngularNorm
