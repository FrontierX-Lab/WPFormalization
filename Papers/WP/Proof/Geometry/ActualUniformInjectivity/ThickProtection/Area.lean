import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Unchanged
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ProjectionArea.Filled
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.ProjectedLength

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.ShortCollarSelection WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal
open Set Metric MeasureTheory Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Actual injection of the relative disk from the SAME old projection
ball and ALL original deck displacements, not a new metric-radius field. -/
lemma relative_disk_projection_injective (d : ℝ) (hd : 0<d) (x : ℍ)
    (a : ℝ) (ha : 0≤a) (haq : a≤1/4) (hsmall : 2*a<d/8)
    (hmove : ∀gamma : C.lift.group, gamma≠1 → d≤dist x ((gamma:SL(2,ℝ)) • x)) :
    InjOn (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z))
      (ball (x:ℂ) (a*x.im)) := by
  have hgeo (z : ℂ) (hz : z∈ball (x:ℂ) (a*x.im)) :=
    relative_disk_hyperbolic_bound x a ha haq z
      (by simpa only [mem_ball,dist_eq_norm] using (show dist z (x:ℂ)<a*x.im from hz).le)
  have hmem (z : ℂ) (hz : z∈ball (x:ℂ) (a*x.im)) :
      UpperHalfPlane.ofComplex z∈ball x (d/8) := by
    simpa only [mem_ball,dist_comm] using (hgeo z hz).2.2.2.trans_lt hsmall
  have hi := (RegularizationCore.original_projection_ball_of_large_movers C.lift.group x d hd hmove).1
  intro z hz w hw he
  have hh := hi.injective (a₁:=⟨UpperHalfPlane.ofComplex z,hmem z hz⟩)
    (a₂:=⟨UpperHalfPlane.ofComplex w,hmem w hw⟩) he
  have hc := congrArg (fun p : ball x (d/8) => (p.val:ℂ)) hh
  have hcz : (UpperHalfPlane.ofComplex z:ℂ)=z :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hgeo z hz).1)
  have hcw : (UpperHalfPlane.ofComplex w:ℂ)=w :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hgeo w hw).1)
  change (UpperHalfPlane.ofComplex z:ℂ)=(UpperHalfPlane.ofComplex w:ℂ) at hc
  rwa [hcz,hcw] at hc

/-- True uniform thick-region ball area. The unchanged weight on one
relative disk supplies its actual C1 paths and actual original area; all
imaginary-height factors cancel exactly. -/
theorem actual_thick_intrinsic_ball_area (d : ℝ) (hd : 0<d) (x : ℍ)
    (a : ℝ) (ha : 0<a) (haq : a≤1/4) (hprotect : 2*a<protectionRadius) (hsmall : 2*a<d/8)
    (hC : ∀j : Fin C.atlas.count, OrbitSurface.projection C.lift.group x∉
      range (uniformTail C j protectedCuspDepth protectedCuspDepth_positive))
    (hL : ∀c : Classes.Primitive C.lift.group, Classes.length C.lift.group c≤collarDelta →
      OrbitSurface.projection C.lift.group x∉fourBuffer C.lift.group c)
    (hmove : ∀gamma : C.lift.group, gamma≠1 → d≤dist x ((gamma:SL(2,ℝ)) • x)) :
    ENNReal.ofReal (Real.pi*a^2/4)≤areaMeasure (actualWeight C)
      {q | intrinsicEDist (actualWeight C) (oldPoint C.lift.group (OrbitSurface.projection C.lift.group x)) q<
        ENNReal.ofReal (2*a)} := by
  let S := ball (x:ℂ) (a*x.im)
  have hS : MeasurableSet S := isOpen_ball.measurableSet
  have hwin (z : ℂ) (hz : ‖z-(x:ℂ)‖≤a*x.im) :=
    relative_disk_weight C x a ha.le haq hprotect hC hL z hz
  have hinj := relative_disk_projection_injective C d hd x a ha.le haq hsmall hmove
  have harea := old_projection_image_area C S hS
    (fun z hz => (hwin z (by simpa only [dist_eq_norm] using (show dist z (x:ℂ)<a*x.im from hz).le)).1) hinj
  have hcenter : oldProjection C (x:ℂ)=oldPoint C.lift.group (OrbitSurface.projection C.lift.group x) := by
    unfold oldProjection
    rw [UpperHalfPlane.ofComplex_apply]
  have hsqrt : Real.sqrt (4/x.im^2)=2/x.im := by
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤4),Real.sqrt_sq_eq_abs,abs_of_pos x.im_pos]
    norm_num
  have himage : oldProjection C '' S⊆
      {q | intrinsicEDist (actualWeight C) (oldPoint C.lift.group (OrbitSurface.projection C.lift.group x)) q<
        ENNReal.ofReal (2*a)} := by
    rintro _ ⟨z,hz,rfl⟩
    have hn : ‖z-(x:ℂ)‖<a*x.im := by
      simpa only [dist_eq_norm] using (show dist z (x:ℂ)<a*x.im from hz)
    have hdist := old_projection_straight_bound C (x:ℂ) z (a*x.im) (4/x.im^2)
      (fun z hz => (hwin z hz).1) (fun z hz => (hwin z hz).2.2.2) hn.le
    rw [hcenter,hsqrt] at hdist
    apply hdist.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (show 0<2*a by positivity)).mpr
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ x.im_pos).mpr
    nlinarith
  apply le_trans ?_ (measure_mono himage)
  rw [harea]
  calc
    _ = ENNReal.ofReal (1/(4*x.im^2))*volume S := by
      have hpi : (NNReal.pi:ℝ≥0∞)=ENNReal.ofReal Real.pi := by
        rw [←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
      rw [Complex.volume_ball,hpi,←ENNReal.ofReal_pow (mul_nonneg ha.le x.im_pos.le),
        ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity : (0:ℝ)≤1/(4*x.im^2))]
      apply congrArg ENNReal.ofReal
      field_simp [x.im_ne_zero]
    _ = ∫⁻_z in S, ENNReal.ofReal (1/(4*x.im^2)) := by
      simp only [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ _ := setLIntegral_mono' hS fun z hz => ENNReal.ofReal_le_ofReal
      (hwin z (by simpa only [dist_eq_norm] using (show dist z (x:ℂ)<a*x.im from hz).le)).2.2.1
end WP.V5.Spectral.UniformInjectivity
