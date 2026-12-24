import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.Bands

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspTrace WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Spectral.CuspPhysicalArea
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ:Subgroup SL(2,ℝ)) (f:ActualPDE.Surface Γ→ℂ)

lemma physical_mass_eq (P:SL(2,ℝ)) (Y:ℝ) (hY:Y≠0) (p:ℝ×ℝ):
    ENNReal.ofReal ((1/Y)^2*‖physicalFunction Γ f P Y p‖^2/(1+(1/Y)*p.2)^2)=
    ENNReal.ofReal (1/(Y+p.2)^2)*ENNReal.ofReal (‖physicalFunction Γ f P Y p‖^2):=by
  rw [←ENNReal.ofReal_mul (by positivity : 0≤1/(Y+p.2)^2)]
  apply congrArg ENNReal.ofReal
  have hh:=physical_density_circumference (1/Y) p.2 (one_div_ne_zero hY)
  rw [one_div_one_div] at hh
  rw [hh]
  ring

/-- The complete exterior-buffer energy appears only once, with coefficient
8, rather than separate annulus/tail copies. The annulus includes its waist
endpoint and the tail is strict, so the exact disjoint decomposition holds. -/
theorem actual_angular_mass_outer (P:SL(2,ℝ)) (Y:ℝ) (hY:0<Y)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet):
    (∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ),
      ENNReal.ofReal (1/(Y+p.2)^2)*ENNReal.ofReal (‖physicalFunction Γ f P Y p‖^2)) ≤
    8*(∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioc (-Y/2) 0,
      ENNReal.ofReal (1/(Y+p.2)^2)*ENNReal.ofReal (‖physicalFunction Γ f P Y p‖^2))+
    8*(∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (-Y/2),
      ENNReal.ofReal (‖positiveRadial Γ f P Y p‖^2)):=by
  have hb:0<1/Y:=by positivity
  have ha:annulusStart (1/Y)=-Y/2:=by unfold annulusStart;field_simp
  have hh:=actual_angular_mass_control Γ f P (1/Y) hb hf
  simp only [one_div_one_div,ha,physical_mass_eq Γ f P Y hY.ne'] at hh
  let E:ℝ×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖positiveRadial Γ f P Y p‖^2)
  have hsets:((Ico (0:ℝ) 1) ×ˢ Ioc (-Y/2) 0) ∪ ((Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ))=
      (Ico (0:ℝ) 1) ×ˢ Ioi (-Y/2):=by
    ext p
    simp only [mem_union,mem_prod,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨hp,ha,h0⟩|⟨hp,h0⟩)
      · exact ⟨hp,ha⟩
      · exact ⟨hp,by linarith⟩
    · rintro ⟨hp,ha⟩
      by_cases h0:p.2≤0
      · exact Or.inl ⟨hp,ha,h0⟩
      · exact Or.inr ⟨hp,lt_of_not_ge h0⟩
  have hd:Disjoint ((Ico (0:ℝ) 1) ×ˢ Ioc (-Y/2) 0)
      ((Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ)):=by
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge hp.2.2) hq.2
  have hsplit:(∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (-Y/2),E p)=
      (∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioc (-Y/2) 0,E p)+
      (∫⁻p in (Ico (0:ℝ) 1) ×ˢ Ioi (0:ℝ),E p):=by
    rw [←hsets,lintegral_union (measurableSet_Ico.prod measurableSet_Ioi) hd]
  rw [hsplit,mul_add]
  apply hh.trans
  rw [←add_assoc]
  gcongr
  exact le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞)≤8)

end WP.V5.Spectral.CuspAngularNorm
