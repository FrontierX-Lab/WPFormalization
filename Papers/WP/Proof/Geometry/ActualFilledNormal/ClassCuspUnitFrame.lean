import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.ClassCenter
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Papers.WP.Proof.Geometry.ParabolicClosedHeight

/-! The original cusp's selected signed frame is normalized to unit
primitive period by a dilation. The existing physical stock chart is
read in this frame without a new choice of phase. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.AxisClassification WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicCollar
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.UniformCusps WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Normalization of the specific frame already used by the actual
per-class exponential chart. -/
def classUnitFrame (c : ParabolicCuspClass Γ) : SL(2, ℝ) :=
  cuspClassFrame Γ c * diagonal (Real.log |cuspClassShift Γ c|)

private theorem classUnitFrame_signed (c : ParabolicCuspClass Γ) :
    let b := cuspClassShift Γ c
    inFrame (classUnitFrame Γ c) (cuspClassPrimitive Γ c).val =
      unipotent (b / |b|) ∨
    inFrame (classUnitFrame Γ c) (cuspClassPrimitive Γ c).val =
      -unipotent (b / |b|) := by
  intro b
  let P := cuspClassFrame Γ c
  let D := diagonal (Real.log |b|)
  let a := (cuspClassPrimitive Γ c).val
  have hb : 0 < |b| := abs_pos.mpr (cuspClassShift_ne_zero Γ c)
  have hF : inFrame (P * D) (a : SL(2, ℝ)) = D⁻¹ * inFrame P a * D := by
    unfold inFrame
    group
  have hD : D⁻¹ * unipotent b * D = unipotent (b / |b|) := by
    rw [diagonal_inverse_conjugate_unipotent]
    congr 1
    rw [inv_pow, pow_two, ← Real.exp_add, add_halves, Real.exp_log hb, div_eq_mul_inv, mul_comm]
  change inFrame (P * D) a = _ ∨ inFrame (P * D) a = _
  rw [hF]
  rcases cuspClassFrame_form Γ c with h | h
  · exact Or.inl (h ▸ hD)
  · exact Or.inr (by rw [h,mul_neg,neg_mul,hD])

private theorem classUnitFrame_period_sign (c : ParabolicCuspClass Γ) :
    let b := cuspClassShift Γ c
    b / |b| = 1 ∨ b / |b| = -1 := by
  intro b
  have hb : b ≠ 0 := cuspClassShift_ne_zero Γ c
  rcases lt_or_gt_of_ne hb with hn | hp
  · right
    rw [abs_of_neg hn,div_eq_iff (neg_ne_zero.mpr hb)]
    ring
  · left
    rw [abs_of_pos hp,div_self hb]

/-- The visible old horocycle is periodic with literal period one in the
particular normalized frame used to read the actual stock chart. -/
theorem classUnitFrame_periodic (c : ParabolicCuspClass Γ) (y : {y : ℝ // 0 < y}) :
    Function.Periodic (fun θ : ℝ =>
      OrbitSurface.projection Γ (classUnitFrame Γ c • Cusps.upperPoint θ y)) 1 := by
  let b := cuspClassShift Γ c
  let P := classUnitFrame Γ c
  let d := (cuspClassPrimitive Γ c).val
  have hF := classUnitFrame_signed Γ c
  change inFrame P d = unipotent (b/|b|) ∨ inFrame P d = -unipotent (b/|b|) at hF
  have hAct (z : ℍ) : d • (P • z) = P • ((b/|b|) +ᵥ z) := by
    change (d : SL(2,ℝ)) • (P • z) = _
    simpa using framed_parabolic_zpow P (d : SL(2,ℝ)) (b/|b|) hF (1:ℤ) z
  let f (θ : ℝ) := OrbitSurface.projection Γ (P • Cusps.upperPoint θ y)
  have hPeriod (θ : ℝ) : f (θ + b/|b|) = f θ := by
    have hU : Cusps.upperPoint (θ + b/|b|) y = (b/|b|) +ᵥ (Cusps.upperPoint θ y) := by
      apply UpperHalfPlane.ext_re_im
      · simp [Cusps.upperPoint,UpperHalfPlane.vadd_re,add_comm]
      · simp [Cusps.upperPoint,UpperHalfPlane.vadd_im]
    change OrbitSurface.projection Γ (P • Cusps.upperPoint (θ + b/|b|) y) = f θ
    rw [hU,← hAct,OrbitSurface.projection_smul]
  intro θ
  change f (θ+1) = f θ
  rcases classUnitFrame_period_sign Γ c with hSign | hSign
  · change b/|b| = 1 at hSign
    simpa only [hSign] using hPeriod θ
  · change b/|b| = -1 at hSign
    have h := hPeriod (θ+1)
    rw [hSign,show θ+1+(-1) = θ by ring] at h
    exact h.symm

/-- The given visible primitive has the actual normalized class frame
after deck translation, with the two possible orientations. -/
theorem group_parabolic_unit_frame (c : ParabolicCuspClass Γ)
    (a : primitiveParabolics Γ) (ha : Quotient.mk (parabolicCuspSetoid Γ) a = c) :
    ∃ (g : Γ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ w : ℍ, a.val • (((g : SL(2,ℝ)) * classUnitFrame Γ c) • w) =
        ((g : SL(2,ℝ)) * classUnitFrame Γ c) • (σ +ᵥ w) := by
  let d := cuspClassPrimitive Γ c
  let P := classUnitFrame Γ c
  let b := cuspClassShift Γ c
  have hClass : (Quotient.mk (parabolicCuspSetoid Γ) d : ParabolicCuspClass Γ) = c := Quotient.out_eq c
  obtain ⟨g,hEq⟩ := (parabolicCuspClass_eq_iff Γ d a).mp (hClass.trans ha.symm)
  have hF := classUnitFrame_signed Γ c
  change inFrame P d.val = unipotent (b/|b|) ∨
    inFrame P d.val = -unipotent (b/|b|) at hF
  have hS : b/|b| = 1 ∨ b/|b| = -1 := classUnitFrame_period_sign Γ c
  rcases hEq with h | h
  · refine ⟨g,b/|b|,hS,fun w => ?_⟩
    have hAct := framed_parabolic_zpow P (d.val : SL(2,ℝ)) (b/|b|) hF (1:ℤ) w
    have hAct' : (d.val : SL(2,ℝ)) • (P • w) = P • ((b/|b|) +ᵥ w) := by simpa using hAct
    change (a.val : SL(2,ℝ)) • (((g : SL(2,ℝ)) * P) • w) =
      ((g : SL(2,ℝ)) * P) • ((b/|b|) +ᵥ w)
    rw [h]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,hAct']
  · have hNeg : -(b/|b|) = 1 ∨ -(b/|b|) = -1 := by
      rcases hS with hS | hS
      · exact Or.inr (by rw [hS])
      · exact Or.inl (by rw [hS,neg_neg])
    refine ⟨g,-(b/|b|),hNeg,fun w => ?_⟩
    have hAct := framed_parabolic_zpow P (d.val : SL(2,ℝ)) (b/|b|) hF (-1:ℤ) w
    have hAct' : (d.val : SL(2,ℝ))⁻¹ • (P • w) = P • ((-(b/|b|)) +ᵥ w) := by simpa using hAct
    change (a.val : SL(2,ℝ)) • (((g : SL(2,ℝ)) * P) • w) =
      ((g : SL(2,ℝ)) * P) • ((-(b/|b|)) +ᵥ w)
    rw [h]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,hAct']

theorem classUnitFrame_coordinate (c : ParabolicCuspClass Γ) (z : ℍ) :
    (((classUnitFrame Γ c)⁻¹ • z : ℍ) : ℂ) =
      ((cuspClassFrame Γ c)⁻¹ • z : ℍ) / (|cuspClassShift Γ c| : ℝ) := by
  have hB := abs_pos.mpr (cuspClassShift_ne_zero Γ c)
  rw [classUnitFrame,mul_inv_rev,mul_smul,diagonal_inv,diagonal_smul,
    UpperHalfPlane.coe_pos_real_smul]
  change Real.exp (-Real.log |cuspClassShift Γ c|) • (((cuspClassFrame Γ c)⁻¹ • z : ℍ) : ℂ) = _
  rw [Real.exp_neg,Real.exp_log hB]
  simp [Complex.real_smul,div_eq_mul_inv,mul_comm]

theorem classUnitFrame_height (c : ParabolicCuspClass Γ) (z : ℍ) :
    ((classUnitFrame Γ c)⁻¹ • z).im =
      ((cuspClassFrame Γ c)⁻¹ • z).im / |cuspClassShift Γ c| := by
  rw [← UpperHalfPlane.coe_im,classUnitFrame_coordinate Γ c z,
    Complex.div_ofReal_im,UpperHalfPlane.coe_im]

/-- Height in the normalized actual cusp frame is equivalent to the
original strict displacement criterion for the chosen representative. -/
theorem classUnitFrame_displacement_iff (c : ParabolicCuspClass Γ) (z : ℍ)
    (e : ℝ) (he : 0 < e) :
    z ∈ displacementRegion (cuspClassPrimitive Γ c).val e ↔
      uniformHeight e < ((classUnitFrame Γ c)⁻¹ • z).im := by
  have hB := abs_pos.mpr (cuspClassShift_ne_zero Γ c)
  rw [classUnitFrame_height Γ c z,lt_div_iff₀ hB,
    WP.Geometry.HyperbolicDirichlet.mem_displacementRegion_iff_actual_height
    (cuspClassFrame Γ c) (cuspClassPrimitive Γ c).val (cuspClassShift Γ c) e he
    (cuspClassFrame_form Γ c) z]
  have h : uniformHeight e * |cuspClassShift Γ c| =
      WP.Geometry.HyperbolicDirichlet.actualHorocycleHeight (cuspClassShift Γ c) e := by
    unfold uniformHeight WP.Geometry.HyperbolicDirichlet.actualHorocycleHeight
    ring
  rw [h]

/-- The same closed horocycle is read through the weak displacement
cutoff, so the retained boundary is the original physical seam. -/
theorem classUnitFrame_closed_displacement_iff (c : ParabolicCuspClass Γ) (z : ℍ)
    (e : ℝ) (he : 0 < e) :
    dist z ((cuspClassPrimitive Γ c).val • z) ≤ 2*e ↔
      uniformHeight e ≤ ((classUnitFrame Γ c)⁻¹ • z).im := by
  let b := cuspClassShift Γ c
  let P := cuspClassFrame Γ c
  have hB : 0 < |b| := abs_pos.mpr (cuspClassShift_ne_zero Γ c)
  have hE : 0 < |b| / (2 * Real.sinh e) :=
    div_pos hB (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))
  change dist z (((cuspClassPrimitive Γ c).val : SL(2,ℝ)) • z) ≤ 2*e ↔ _
  rw [parabolic_closed_displacement_coordinate_height P
    (cuspClassPrimitive Γ c).val b (cuspClassFrame_form Γ c)
    (cuspClassShift_ne_zero Γ c) e he z]
  change Real.log (|b| / (2 * Real.sinh e)) ≤ Real.log (P⁻¹ • z).im ↔ _
  rw [Real.log_le_log_iff hE (P⁻¹ • z).im_pos,
    classUnitFrame_height Γ c z,le_div_iff₀ hB]
  change _ ≤ (P⁻¹ • z).im ↔ _ ≤ (P⁻¹ • z).im
  rw [show uniformHeight e * |b| = |b| / (2 * Real.sinh e) by unfold uniformHeight; ring]

/-- A point in any deck translate of the stock horoball belongs to the
same actual stock chart on the filled quotient. -/
theorem oldPoint_mem_center_source_of_unit_height (c : ParabolicCuspClass Γ)
    (g : Γ) (z : ℍ)
    (hz : uniformHeight fillCut < ((((g : SL(2,ℝ)) * classUnitFrame Γ c)⁻¹) • z).im) :
    oldPoint Γ (OrbitSurface.projection Γ z) ∈ (centerFilledChart Γ c).source := by
  apply (oldPoint_mem_center_source_iff _ _ _).mpr
  rw [range_classDiskMap,cuspClassRegionAt_representative]
  refine ⟨(g : SL(2,ℝ))⁻¹ • z,?_,OrbitSurface.projection_smul Γ g⁻¹ z⟩
  apply (classUnitFrame_displacement_iff Γ c _ fillCut fillCut_pos).mpr
  simpa only [mul_inv_rev,mul_smul] using hz

/-- The actual stock chart reads the literal normalized exponential of
every translated upstairs lift in the stock horoball. -/
theorem class_center_coordinate_all_decks (c : ParabolicCuspClass Γ)
    (g : Γ) (z : ℍ)
    (hz : uniformHeight fillCut < ((((g : SL(2,ℝ)) * classUnitFrame Γ c)⁻¹) • z).im) :
    centerFilledChart Γ c (oldPoint Γ (OrbitSurface.projection Γ z)) =
      expDisk ((((g : SL(2,ℝ)) * classUnitFrame Γ c)⁻¹) • z : ℍ) := by
  let w : ℍ := (g : SL(2,ℝ))⁻¹ • z
  have hProj : OrbitSurface.projection Γ w = OrbitSurface.projection Γ z :=
    OrbitSurface.projection_smul Γ g⁻¹ z
  have hMem : w ∈ displacementRegion (cuspClassPrimitive Γ c).val fillCut :=
    (classUnitFrame_displacement_iff Γ c w fillCut fillCut_pos).mpr
      (by simpa only [mul_inv_rev,mul_smul,w] using hz)
  rw [← hProj,class_center_coordinate_projection Γ c w hMem]
  simp only [mul_inv_rev,mul_smul,← show (g : SL(2, ℝ))⁻¹ • z = w from rfl]
  change upstairsCuspQ (cuspClassFrame Γ c) (cuspClassShift Γ c) w =
    expDisk ((classUnitFrame Γ c)⁻¹ • w : ℍ)
  rw [show (((classUnitFrame Γ c)⁻¹ • w : ℍ) : ℂ) = _ from classUnitFrame_coordinate Γ c w]
  simp only [upstairsCuspQ,expDisk,Function.Periodic.qParam]
  congr 1
  push_cast
  ring

end WP.V5.Spectral.ActualFilledNormal
