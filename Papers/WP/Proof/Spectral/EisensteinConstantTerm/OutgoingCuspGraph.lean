import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticCuspResolventFamily
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspPeriodMass
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AnnularFourierIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The literal outgoing physical cusp powers are square-integrable on the
right nonreal half-plane and lie in the original closed differential graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal NNReal ContDiff Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.CuspFourier

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

/-- Original atlas injectivity holds on its actual whole framed width-one
strip above any larger prescribed physical height. -/
theorem original_atlas_strip_injOn {Y : ℝ} (hY : C.height j≤Y) :
    InjOn (OrbitSurface.projection Γ) ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 Y) := by
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
  let p : Cusps.Cylinder (C.height j) := ⟨(z.re,z.im),⟨hz.1,hY.trans_lt hz.2⟩⟩
  let q : Cusps.Cylinder (C.height j) := ⟨(w.re,w.im),⟨hw.1,hY.trans_lt hw.2⟩⟩
  have hEq : Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j) p =
      Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j) q := by
    change OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩) =
      OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩)
    rwa [upperPoint_coordinates,upperPoint_coordinates]
  have hPair := congrArg Subtype.val (C.injective j hEq)
  have hZw : z=w := UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst hPair) (congrArg Prod.snd hPair))
  rw [hZw]

private theorem original_atlas_tail_strip_eq :
    range (Cusps.tailMap Γ (C.scaling j) (C.height j) (C.height_pos j)) =
      OrbitSurface.projection Γ '' ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 (C.height j)) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    let z := Cusps.upperPoint q.val.1 ⟨q.val.2,(C.height_pos j).trans q.property.2⟩
    refine ⟨C.scaling j • z,⟨z,?_,rfl⟩,rfl⟩
    change z.re∈ Ico (0:ℝ) 1 ∧ C.height j<z.im
    simpa [z,Cusps.upperPoint] using q.property
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨⟨(z.re,z.im),⟨hz.1,hz.2⟩⟩,?_⟩
    change OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩) = _
    rw [upperPoint_coordinates]

/-- A cutoff physical height power is square-integrable for real part
less than one half, exactly with the original width-one hyperbolic area. -/
theorem original_outgoing_cusp_profile_memLp (s : ℂ) (hs : s.re<1/2)
    {T : ℝ} (hT : C.height j<T) :
    MemLp (originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) := by
  let Y := C.height j
  have hY : 0<Y := C.height_pos j
  let b := originalIncomingCuspWave Γ C j s T
  let g (p : ActualPDE.Surface Γ) := ‖b p‖^2
  have hC : Continuous b := continuous_of_zeroExtendedLift_continuousOn Γ
    (original_incoming_cusp_wave_smooth Γ C j s hT).continuousOn
  let Q := horoballStrip 1 Y
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul (C.scaling j)
  let B := OrbitSurface.projection Γ '' (e '' Q)
  have hQ : MeasurableSet Q := measurableSet_horoballStrip _ _
  have he : MeasurableSet (e '' Q) := e.measurableEmbedding.measurableSet_image.mpr hQ
  have hInj : InjOn (OrbitSurface.projection Γ) (e '' Q) :=
    original_atlas_strip_injOn Γ C j le_rfl
  have hB : MeasurableSet B :=
    he.image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn hInj
  have he₀ : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ (C.scaling j)) volume
  have heMP : MeasurePreserving e (volume.restrict Q) (volume.restrict (e '' Q)) := by
    refine ⟨e.measurable,?_⟩
    have h := e.measurableEmbedding.restrict_map (volume : Measure ℍ) (e '' Q)
    rw [he₀.map_eq,Set.preimage_image_eq _ e.injective] at h
    exact h.symm
  have hMP : MeasurePreserving (OrbitSurface.projection Γ ∘ e) (volume.restrict Q)
      ((ActualPDE.surfaceArea Γ).restrict B) :=
    (OrbitSurface.measurePreserving_projection_area_restrict Γ he hInj).comp heMP
  let h (y : ℝ) := y^(2*s.re-2)
  let μ₁ := (volume : Measure ℝ).restrict (Ico 0 1)
  let μ₂ := (volume : Measure ℝ).restrict (Ioi Y)
  let ρ (q : ℝ×ℝ) := ENNReal.ofReal (1/q.2^2)
  let W (q : ℝ×ℝ) := q.2^(2*s.re)
  have hI : Integrable h μ₂ := integrableOn_Ioi_rpow_of_lt (by linarith) hY
  have hProd : Integrable (fun q : ℝ×ℝ => h q.2) (μ₁.prod μ₂) :=
    hI.comp_snd μ₁
  have hρ : Measurable ρ := by dsimp [ρ]; fun_prop
  have hW : Integrable W ((μ₁.prod μ₂).withDensity ρ) := by
    apply (integrable_withDensity_iff_integrable_smul' hρ (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    apply hProd.congr
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioi)] with q hq
    have hq0 := hY.trans hq.2
    change h q.2 = (ENNReal.ofReal (1/q.2^2)).toReal • W q
    rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    unfold h W
    rw [one_div,←Real.rpow_natCast,←Real.rpow_neg hq0.le,←Real.rpow_add hq0]
    congr 1
    ring
  have hMajor : IntegrableOn (fun z : ℍ => z.im^(2*s.re)) Q :=
    (original_unit_strip_height_measurePreserving Y hY).integrable_comp_of_integrable hW
  have hGq : IntegrableOn (g ∘ (OrbitSurface.projection Γ ∘ e)) Q := by
    apply hMajor.mono' ((hC.norm.pow 2).measurable.comp (OrbitSurface.measurable_projection Γ |>.comp e.measurable)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hQ] with z hz
    have hqz : OrbitSurface.projection Γ (e z) =
        Cusps.horocyclePoint Γ (C.scaling j) z.re ⟨z.im,z.im_pos⟩ := by
      change OrbitSurface.projection Γ (C.scaling j • z) =
        OrbitSurface.projection Γ (C.scaling j • Cusps.upperPoint z.re ⟨z.im,z.im_pos⟩)
      rw [upperPoint_coordinates]
    have hAt : b (OrbitSurface.projection Γ (e z)) = incomingCuspRadialProfile s T z.im := by
      rw [hqz]
      exact cuspProfile_deep_horocycle Γ C j _ hT (fun _ => incomingCuspRadialProfile_zero s)
        z.re ⟨z.im,z.im_pos⟩ hz.2
    change ‖‖b (OrbitSurface.projection Γ (e z))‖^2‖ ≤ z.im^(2*s.re)
    rw [hAt,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),incomingCuspRadialProfile,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _),
      Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos]
    have h := mul_le_of_le_one_left (Real.rpow_nonneg z.im_pos.le s.re) (Real.smoothTransition.le_one (z.im-T))
    have h1 : 0 ≤ Real.smoothTransition (z.im-T)*z.im^s.re :=
      mul_nonneg (Real.smoothTransition.nonneg _) (Real.rpow_nonneg z.im_pos.le s.re)
    calc
      _ ≤ (z.im^s.re)^2 := pow_le_pow_left₀ h1 h 2
      _ = z.im^(s.re*((2:ℕ):ℝ)) := (Real.rpow_mul_natCast z.im_pos.le _ _).symm
      _ = _ := by norm_num [mul_comm]
  have hgMeas : AEStronglyMeasurable g ((ActualPDE.surfaceArea Γ).restrict B) :=
    (hC.norm.pow 2).aestronglyMeasurable
  have hGB : IntegrableOn g B (ActualPDE.surfaceArea Γ) := (hMP.integrable_comp hgMeas).mp hGq
  have hOut : ∀ p ∉ B, g p=0 := by
    intro p hp
    have heq : b p=0 := cuspProfile_zero_of_outside_native_tail Γ C j _ hT
      (fun _ => incomingCuspRadialProfile_zero s) p (by
        rw [original_atlas_tail_strip_eq Γ C j]
        exact hp)
    simp [g,heq]
  exact (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr
    (hGB.integrable_of_forall_notMem_eq_zero hOut)

/-- On the square-integrable side, the original cutoff height power
belongs to the literal closed differential graph with its exact compact force. -/
theorem original_outgoing_cusp_profile_closed_graph
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (s : ℂ) (hs : s.re<1/2) {T : ℝ} (hT : C.height j<T)
    (F : ActualOperator.H Γ)
    (hF : (F : ActualPDE.Surface Γ → ℂ) =ᵐ[ActualPDE.surfaceArea Γ] explicitActualCuspForce Γ C j s T) :
    ∃ hb : MemLp (originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ),
      let w := hb.toLp (originalIncomingCuspWave Γ C j s T)
      (w,(s*(1-s)) • w+F) ∈ (laplacian Γ hG).graph := by
  let b := originalIncomingCuspWave Γ C j s T
  let r := explicitActualCuspForce Γ C j s T
  let eigenvalue := s*(1-s)
  let v := eigenvalue • b+r
  have hb : MemLp b 2 (ActualPDE.surfaceArea Γ) :=
    original_outgoing_cusp_profile_memLp Γ C j s hs hT
  have hr : MemLp r 2 (ActualPDE.surfaceArea Γ) := (memLp_congr_ae hF).mp (Lp.memLp F)
  have hR : hr.toLp r=F := Lp.ext (hr.coeFn_toLp.trans hF.symm)
  have hV : MemLp v 2 (ActualPDE.surfaceArea Γ) := (hb.const_smul eigenvalue).add hr
  have hP (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ b z = v (OrbitSurface.projection Γ z) := by
    have h := explicit_actual_cusp_force_eq_defect Γ C j s hT z
    change ActualPDE.positiveHyperbolicExpression Γ b z - eigenvalue*b (OrbitSurface.projection Γ z) =
      r (OrbitSurface.projection Γ z) at h
    change _ = eigenvalue*b (OrbitSurface.projection Γ z)+r (OrbitSurface.projection Γ z)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  refine ⟨hb,?_⟩
  have hG' := actual_smooth_pair_mem_closed_laplacian_graph Γ hG b v
    ⟨original_incoming_cusp_wave_smooth Γ C j s hT,hb⟩ hV hP
  change (hb.toLp b,hV.toLp v) ∈ (laplacian Γ hG).graph at hG'
  rw [MemLp.toLp_add (hb.const_smul eigenvalue) hr,MemLp.toLp_const_smul,hR] at hG'
  exact hG'

#print axioms original_atlas_strip_injOn
#print axioms original_outgoing_cusp_profile_memLp
#print axioms original_outgoing_cusp_profile_closed_graph

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
