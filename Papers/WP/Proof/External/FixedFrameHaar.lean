import Papers.WP.Proof.Local.TupleIntegral.FrameHaarCoordinates
import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Math.Geometry.PoincareAreaBasic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The Iwasawa area-times-angle formula on the actual PSL₂ group. Left
translation preserves hyperbolic area and shifts the angle in the circle
of period π. The proper root orbit map gives a compact set of finite,
positive mass. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.FrameHaar.Classical
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project project_neg)

private theorem rotation_add (a b : ℝ) :
    Representation.rotation (a + b) = Representation.rotation a * Representation.rotation b := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [Representation.rotation, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

private theorem rotation_periodic :
    Function.Periodic (fun a => project (Representation.rotation a)) Real.pi := by
  intro a
  have h : Representation.rotation (a + Real.pi) = -(Representation.rotation a) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_neg]
    fin_cases i <;> fin_cases j <;> simp [Representation.rotation, Real.cos_add, Real.sin_add]
  exact (congrArg project h).trans (project_neg _)

private theorem exists_rotation_of_smul_I (g : PSL2) (hg : g • UpperHalfPlane.I = UpperHalfPlane.I) :
    ∃ t : ℝ, project (Representation.rotation t) = g := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have hfix : Matrix.SpecialLinearGroup.mapGL ℝ A • UpperHalfPlane.I = UpperHalfPlane.I := hg
  obtain ⟨hd, ho⟩ := (UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (by simp)).mp hfix
  change A 0 0 = A 1 1 at hd
  change A 0 1 = -A 1 0 at ho
  have ho' : A 1 0 = -(A 0 1) := by linarith
  let w : ℂ := ⟨A 0 0, A 0 1⟩
  have hsq : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change A 0 0 * A 0 0 + A 0 1 * A 0 1 = 1
    have hdet := A.property
    rw [Matrix.det_fin_two, ← hd, ho'] at hdet
    nlinarith
  have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hc : Real.cos w.arg = A 0 0 := by simpa only [hw, one_mul] using Complex.norm_mul_cos_arg w
  have hs : Real.sin w.arg = A 0 1 := by simpa only [hw, one_mul] using Complex.norm_mul_sin_arg w
  refine ⟨w.arg, congrArg project ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Representation.rotation, hc, hs, hd, ho']

private theorem left_mul_modelFrame (g : PSL2) (z : ℍ) :
    ∃ a : ℝ, ∀ t : ℝ, g * modelFrame (z, t) = modelFrame (g • z, a + t) := by
  let sectionFrame (x : ℍ) : PSL2 := project (UpperHalfPlane.toSL2R x)
  have hsection (x : ℍ) : sectionFrame x • UpperHalfPlane.I = x := UpperHalfPlane.toSL2R_smul_I x
  let k := (sectionFrame (g • z))⁻¹ * g * sectionFrame z
  have hk : k • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (((sectionFrame (g • z))⁻¹ * g) * sectionFrame z) • UpperHalfPlane.I = _
    simp only [mul_smul, hsection]
    simpa only [hsection] using inv_smul_smul (sectionFrame (g • z)) UpperHalfPlane.I
  obtain ⟨a, ha⟩ := exists_rotation_of_smul_I k hk
  refine ⟨a, fun t => ?_⟩
  change g * (sectionFrame z * project (Representation.rotation t)) =
    sectionFrame (g • z) * project (Representation.rotation (a + t))
  rw [rotation_add, map_mul, ha]
  dsimp [k]
  group

private theorem lintegral_rotation_shift (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hperiod : Function.Periodic f Real.pi) (a : ℝ) :
    (∫⁻ t, f (a + t) ∂rotationAngleLaw) = ∫⁻ t, f t ∂rotationAngleLaw := by
  let : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let F : AddCircle Real.pi → ℝ≥0∞ := Quotient.lift f (by
    intro x y hxy
    have hxy' : (QuotientAddGroup.leftRel (AddSubgroup.zmultiples Real.pi)) x y := hxy
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hxy'
    obtain ⟨n, hn⟩ := hxy'
    have he : x + n • Real.pi = y := by rw [hn]; abel
    exact ((hperiod.zsmul n) x).symm.trans (congrArg f he))
  have hF (t : ℝ) : F (t : AddCircle Real.pi) = f t := rfl
  have hmeas : Measurable F := by
    have he : F = fun x =>
        f ((AddCircle.measurableEquivIco Real.pi 0 x : Set.Ico 0 (0 + Real.pi)) : ℝ) := by
      funext x
      rw [← hF]
      exact congrArg F ((AddCircle.measurableEquivIco Real.pi 0).symm_apply_apply x).symm
    rw [he]
    exact hf.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco Real.pi 0).measurable)
  have hlift (J : AddCircle Real.pi → ℝ≥0∞) :
      (∫⁻ t : ℝ, J (t : AddCircle Real.pi) ∂rotationAngleLaw) =
        (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ x : AddCircle Real.pi, J x := by
    rw [rotationAngleLaw, lintegral_smul_measure, smul_eq_mul, restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using congrArg ((ENNReal.ofReal Real.pi)⁻¹ * ·)
      (AddCircle.lintegral_preimage Real.pi 0 J)
  calc
    (∫⁻ t, f (a + t) ∂rotationAngleLaw) =
        ∫⁻ t : ℝ, F ((a : AddCircle Real.pi) + (t : AddCircle Real.pi)) ∂rotationAngleLaw := by
      apply lintegral_congr
      intro t
      rw [← AddCircle.coe_add, hF]
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ x : AddCircle Real.pi, F ((a : AddCircle Real.pi) + x) :=
      hlift (fun x => F ((a : AddCircle Real.pi) + x))
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ x : AddCircle Real.pi, F x := by
      rw [(measurePreserving_add_left volume (a : AddCircle Real.pi)).lintegral_comp hmeas]
    _ = ∫⁻ t, f t ∂rotationAngleLaw := by simpa only [hF] using (hlift F).symm

private theorem modelFrameHaar_isMulLeftInvariant : modelFrameHaar.IsMulLeftInvariant := by
  let := rotationAngleLaw_isProbability
  constructor
  intro g
  have hmodel := continuous_modelFrame.measurable
  have hleft : Measurable (fun p : ℍ × ℝ => g * modelFrame p) :=
    (continuous_const.mul continuous_modelFrame).measurable
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [modelFrameHaar, Measure.map_map (measurable_const_mul g) hmodel]
  change (∫⁻ x, f x ∂Measure.map (fun p : ℍ × ℝ => g * modelFrame p)
    (volume.prod rotationAngleLaw)) = ∫⁻ x, f x ∂Measure.map modelFrame (volume.prod rotationAngleLaw)
  rw [lintegral_map hf hleft, lintegral_map hf hmodel]
  rw [lintegral_prod (fun p : ℍ × ℝ => f (g * modelFrame p)) (hf.comp hleft).aemeasurable,
    lintegral_prod (fun p : ℍ × ℝ => f (modelFrame p)) (hf.comp hmodel).aemeasurable]
  let J (z : ℍ) := ∫⁻ t : ℝ, f (modelFrame (z, t)) ∂rotationAngleLaw
  have hJ : Measurable J := (hf.comp hmodel).lintegral_prod_right'
  calc
    (∫⁻ z : ℍ, ∫⁻ t : ℝ, f (g * modelFrame (z, t)) ∂rotationAngleLaw) =
        ∫⁻ z : ℍ, J (g • z) := by
      apply lintegral_congr
      intro z
      obtain ⟨a, ha⟩ := left_mul_modelFrame g z
      simp_rw [ha]
      refine lintegral_rotation_shift (fun t => f (modelFrame (g • z, t))) ?_ ?_ a
      · exact hf.comp (hmodel.comp (measurable_const.prodMk measurable_id))
      · intro t
        change f (project (UpperHalfPlane.toSL2R (g • z)) * project (Representation.rotation (t + Real.pi))) =
          f (project (UpperHalfPlane.toSL2R (g • z)) * project (Representation.rotation t))
        exact congrArg (fun p => f (project (UpperHalfPlane.toSL2R (g • z)) * p))
          (rotation_periodic t)
    _ = ∫⁻ z : ℍ, J z := (WP.V5.RootedHolonomy.measurePreserving_psl g).lintegral_comp hJ

/-- The fixed Iwasawa measure `dx dy/y² × dθ/π` is Haar on PSL₂,
with the normalization of Marklof–Vinogradov (A.5)–(A.6). -/
theorem modelFrameHaar_isHaarMeasure : Measure.IsHaarMeasure modelFrameHaar := by
  let := modelFrameHaar_isMulLeftInvariant
  let := rotationAngleLaw_isProbability
  let root (g : PSL2) : ℍ := g • UpperHalfPlane.I
  let ball := Metric.closedBall UpperHalfPlane.I 1
  let K := root ⁻¹' ball
  have hball : IsCompact ball := isCompact_closedBall _ _
  have hprop : IsProperMap root := WP.V5.RootedHolonomy.isProperMap_psl_smul_I
  have hK : IsCompact K := hprop.isCompact_preimage hball
  have hInterior : (interior K).Nonempty := by
    let U := root ⁻¹' Metric.ball UpperHalfPlane.I 1
    have hopen : IsOpen U := Metric.isOpen_ball.preimage hprop.continuous
    have hU : U ⊆ K := preimage_mono Metric.ball_subset_closedBall
    refine ⟨1, interior_mono hU ?_⟩
    rw [hopen.interior_eq]
    change (1 : PSL2) • UpperHalfPlane.I ∈ Metric.ball UpperHalfPlane.I 1
    simp
  have hMass : modelFrameHaar K = (volume : Measure ℍ) ball := by
    have hpre : modelFrame ⁻¹' K = ball ×ˢ (univ : Set ℝ) := by
      ext p
      change (modelFrame p • UpperHalfPlane.I ∈ ball) ↔ p.1 ∈ ball ∧ p.2 ∈ (univ : Set ℝ)
      simp only [modelFrame_smul_I, mem_univ, and_true]
    rw [modelFrameHaar, Measure.map_apply continuous_modelFrame.measurable hK.isClosed.measurableSet,
      hpre, Measure.prod_prod, measure_univ, mul_one]
  apply Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K hK hInterior
  · rw [hMass]
    have hpos := Metric.measure_ball_pos (volume : Measure ℍ) UpperHalfPlane.I (zero_lt_one : (0 : ℝ) < 1)
    exact ne_of_gt (hpos.trans_le (measure_mono Metric.ball_subset_closedBall))
  · exact (hMass.trans_lt hball.measure_lt_top).ne

end WP.V5.Local.FrameHaar.Classical
