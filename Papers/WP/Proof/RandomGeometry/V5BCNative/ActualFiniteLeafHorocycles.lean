import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Atlas
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualProjection
import Papers.WP.Proof.Geometry.ActualUnitCuspOldWindow
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive
import Papers.WP.Proof.Geometry.HyperbolicParabolicDeformation
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! The original leaf folds give a jointly measurable point on each
physical unit horocycle. The height-one sets are identified by the
displacement of the same primitive element on the same old quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.BC.Geometry Common CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.CuspFourier WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation

private theorem leafTranslation_action (z : ℍ) :
    leafTranslation • z = (1 : ℝ) +ᵥ z := by
  change leafTranslationSL • z = _
  exact unipotent_smul 1 z

/-- A point read from the literal address, with the normalized leaf chart
at height one. The point is defined for every address so that the same
formula can be composed measurably with a variable contour address. -/
def finiteLeafHorocycleRepresentative (t : StrictFiniteTree 0) (a : Option (List Bool)) : ℍ :=
  chartAt (.inl t.val) a • UpperHalfPlane.I

theorem measurable_finiteLeafHorocycleRepresentative :
    Measurable (fun q : StrictFiniteTree 0 × Option (List Bool) =>
      finiteLeafHorocycleRepresentative q.1 q.2) :=
  (measurable_chartAt.comp
    ((measurable_inl.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd)).smul measurable_const

private theorem unit_frame_horizontal_displacement (D : PSL2) (z : ℍ) :
    dist z ((D * leafTranslation * D⁻¹) • z) =
      2 * Real.arsinh (1 / (2 * (D⁻¹ • z).im)) := by
  rw [← (isometry_smul ℍ D⁻¹).dist_eq z ((D * leafTranslation * D⁻¹) • z)]
  simp only [mul_smul,inv_smul_smul,leafTranslation_action,horizontal_displacement,abs_one]

private theorem finite_leaf_frame_height_eq (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (j : Fin (t.val.1.numLeaves+1)) (z : ℍ) :
    let A := R.cusps.atlas.scaling (R.cusps.labels ⟨j.val,by omega⟩)
    let B := R.geometry.atlas.chart (R.leafLabels j).val
    (A⁻¹ • z).im = (B⁻¹ • z).im := by
  intro A B
  let i : Fin (t.val.1.numLeaves+2) := ⟨j.val,by omega⟩
  let U := R.cusps.atlas.generator (R.cusps.labels i)
  have hU : (QuotientGroup.mk (U : SL(2,ℝ)) : PSL2) = B * leafTranslation * B⁻¹ :=
    (R.cusps.lift.projects U).trans ((R.cusps.generator_eq i).symm.trans (R.leaf_generator j))
  have hFrame : inFrame A U = unipotent 1 ∨ inFrame A U = -unipotent 1 :=
    atlas_generator_signed_frame R.cusps.lift.group R.cusps.atlas (R.cusps.labels i)
  have hLift : dist z ((U : SL(2,ℝ)) • z) =
      2 * Real.arsinh (1 / (2 * (A⁻¹ • z).im)) := by
    rw [← (isometry_smul ℍ A⁻¹).dist_eq z ((U : SL(2,ℝ)) • z)]
    have hFrameApply : A⁻¹ • ((U : SL(2,ℝ)) • z) = inFrame A U • (A⁻¹ • z) := by
      simp only [inFrame,mul_smul,smul_inv_smul]
    rw [hFrameApply,signed_unipotent_action _ _ hFrame,horizontal_displacement,abs_one]
  have hPoint : (U : SL(2,ℝ)) • z = (B * leafTranslation * B⁻¹) • z := by
    change ((QuotientGroup.mk (U : SL(2,ℝ)) : PSL2) • z) = _
    rw [hU]
  rw [hPoint,unit_frame_horizontal_displacement] at hLift
  have hDen := Real.arsinh_injective ((mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hLift))
  have hA : (A⁻¹ • z).im ≠ 0 := (A⁻¹ • z).im_ne_zero
  have hB : (B⁻¹ • z).im ≠ 0 := (B⁻¹ • z).im_ne_zero
  field_simp [hA,hB] at hDen
  linarith only [hDen]

/-- The height read off in an actual folded leaf chart is the height
in the labelled unit cusp frame, at every original point. -/
theorem actual_finite_leaf_cusp_frame_height_eq (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (j : Fin (t.val.1.numLeaves+1)) (z : ℍ) :
    let A := R.cusps.atlas.scaling (R.cusps.labels ⟨j.val,by omega⟩)
    let B := R.geometry.atlas.chart (R.leafLabels j).val
    (A⁻¹ • z).im = (B⁻¹ • z).im :=
  finite_leaf_frame_height_eq t R j z

/-- The developed height-one line of an actual leaf is the literal
canonical horocycle with that physical label. The atlas and fold charts
have the same width normalization because their generator agrees. -/
theorem finite_leaf_actual_unit_horocycle (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (j : Fin (t.val.1.numLeaves+1)) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let B := R.geometry.atlas.chart (R.leafLabels j).val
    range (fun x : ℝ => projection Γ (B • (⟨⟨x,1⟩,by norm_num⟩ : ℍ))) =
      cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩ := by
  intro Γ B
  let i : Fin (t.val.1.numLeaves+2) := ⟨j.val,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  have hHeight (z : ℍ) : (A⁻¹ • z).im = (B⁻¹ • z).im :=
    finite_leaf_frame_height_eq t R j z
  let D : PSL2 := QuotientGroup.mk A
  have hHeight' (z : ℍ) : (D⁻¹ • z).im = (B⁻¹ • z).im := by
    rw [← show (QuotientGroup.mk A⁻¹ : PSL2) = D⁻¹ from QuotientGroup.mk_inv _ A]
    exact hHeight z
  change range (fun x : ℝ => projection Γ (B • (⟨⟨x,1⟩,by norm_num⟩ : ℍ))) =
    range (fun x : ℝ => projection Γ (D • (⟨⟨x,1⟩,by norm_num⟩ : ℍ)))
  have hPoint (M : PSL2) (z : ℍ) (h : (M⁻¹ • z).im = 1) :
      M • (⟨⟨(M⁻¹ • z).re,1⟩,by norm_num⟩ : ℍ) = z := by
    have he : (⟨⟨(M⁻¹ • z).re,1⟩,by norm_num⟩ : ℍ) = M⁻¹ • z :=
      UpperHalfPlane.ext_re_im rfl h.symm
    rw [he,smul_inv_smul]
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    let z := B • (⟨⟨x,1⟩,by norm_num⟩ : ℍ)
    have hb : (B⁻¹ • z).im = 1 := by rw [show z = _ from rfl,inv_smul_smul]; rfl
    exact ⟨(D⁻¹ • z).re,congrArg (projection Γ) (hPoint D z ((hHeight' z).trans hb))⟩
  · rintro _ ⟨x,rfl⟩
    let z := D • (⟨⟨x,1⟩,by norm_num⟩ : ℍ)
    have hd : (D⁻¹ • z).im = 1 := by rw [show z = _ from rfl,inv_smul_smul]; rfl
    exact ⟨(B⁻¹ • z).re,congrArg (projection Γ) (hPoint B z ((hHeight' z).symm.trans hd))⟩

theorem finiteLeafHorocycleRepresentative_mem_actual (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (j : Fin (t.val.1.numLeaves+1)) :
    projection (actualGroup R.geometry.atlas R.geometry.holonomy)
      (finiteLeafHorocycleRepresentative t (R.leafLabels j).val.val) ∈
      cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩ := by
  unfold finiteLeafHorocycleRepresentative
  rw [← actual_chart_eq_chartAt R.geometry.atlas (R.leafLabels j).val,
    ← finite_leaf_actual_unit_horocycle t R j]
  exact ⟨0,rfl⟩

/-- Every boundary point in a genuine primitive period-one frame belongs
to the original retained core, independently of the choice of frames
used to define the actual projection. -/
theorem original_unit_horocycle_mem_projection_range
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    [Fintype (ParabolicCuspClass Δ)] (a : primitiveParabolics Δ) (A : SL(2,ℝ))
    (hA : inFrame A a.val = unipotent 1 ∨ inFrame A a.val = -unipotent 1)
    (x : ℝ) :
    physicalHorocyclePoint Δ A 1 (by norm_num) x ∈
      range (WP.V5.Brownian.originalSphereUnitCuspProjection Δ) := by
  classical
  let h := actual_complete_unit_cusp_framed_displacement_tail Δ
  let g := h.choose
  let P := h.choose_spec.choose
  let H := h.choose_spec.choose_spec.choose_spec
  let c : ParabolicCuspClass Δ := Quotient.mk (parabolicCuspSetoid Δ) a
  let g' := Function.update g c a
  let P' := Function.update P c A
  have hClass (d : ParabolicCuspClass Δ) : Quotient.mk (parabolicCuspSetoid Δ) (g' d) = d := by
    by_cases hd : d = c
    · subst d
      simp [g',c]
    · exact (congrArg (Quotient.mk (parabolicCuspSetoid Δ))
        (Function.update_of_ne hd a g)).trans (H.1 d)
  have hFrame (d : ParabolicCuspClass Δ) :
      inFrame (P' d) (g' d).val = unipotent 1 ∨
        inFrame (P' d) (g' d).val = -unipotent 1 := by
    by_cases hd : d = c
    · subst d
      simpa only [g',P',Function.update_self] using hA
    · simpa only [g',P',Function.update_of_ne hd] using H.2.1 d
  have hDistinct (c' d : ParabolicCuspClass Δ) (hcd : c' ≠ d) :
      ¬ ∃ b : Δ, (g' d).val = b * (g' c').val * b⁻¹ ∨
        (g' d).val = b * (g' c').val⁻¹ * b⁻¹ := by
    intro he
    have hh := (parabolicCuspClass_eq_iff Δ (g' c') (g' d)).mpr he
    rw [hClass,hClass] at hh
    exact hcd hh
  change _ ∈ range h.choose_spec.choose_spec.choose
  rw [H.2.2.2.2.2.1]
  intro hMem
  obtain ⟨d,hd⟩ := mem_iUnion.mp hMem
  have he : WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ '' ((fun z : ℍ => P d • z) '' horoballStrip 1 1)
      = WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ '' ((fun z : ℍ => P' d • z) '' horoballStrip 1 1) := by
    rw [actual_unit_cusp_region_eq_cut Δ (P d) (g d) (H.2.1 d),H.1,
      actual_unit_cusp_region_eq_cut Δ (P' d) (g' d) (hFrame d),hClass]
  rw [he] at hd
  have hP' : P' c = A := Function.update_self c A P
  have hNot := actual_unit_horocycle_outside_cusp Δ P' g' hFrame hDistinct c d x
  rw [hP'] at hNot
  exact hNot hd

/-- In the actual quotient, any point on an original period-one
horocycle is within distance one of each other point on that horocycle. -/
theorem actual_unit_horocycle_dist_le_one
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (A : SL(2,ℝ)) (a : Δ)
    (hA : inFrame A a = unipotent 1 ∨ inFrame A a = -unipotent 1)
    (x y : ℝ) :
    dist (physicalHorocyclePoint Δ A 1 (by norm_num) x)
      (physicalHorocyclePoint Δ A 1 (by norm_num) y) ≤ 1 := by
  let W (u : ℝ) : ℍ := ⟨⟨u,1⟩,by norm_num⟩
  obtain ⟨k,hk⟩ := exists_integer_horizontal_reduce 1 (y-x) (by norm_num)
  have hRed : (y + (k : ℝ)) - x ∈ Ico (0:ℝ) 1 := by
    simpa only [abs_one,mul_one,add_sub_right_comm] using hk
  have hShift : (k : ℝ) +ᵥ W y = W (y+(k:ℝ)) := by
    apply UpperHalfPlane.ext_re_im
    · simp [W,UpperHalfPlane.vadd_re,add_comm]
    · rw [UpperHalfPlane.vadd_im]
      rfl
  have hPeriod : physicalHorocyclePoint Δ A 1 (by norm_num) (y+(k:ℝ)) =
      physicalHorocyclePoint Δ A 1 (by norm_num) y := by
    have he := framed_parabolic_zpow A (a : SL(2,ℝ)) 1 hA k (W y)
    rw [mul_one,hShift] at he
    change WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • W (y+(k:ℝ))) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • W y)
    rw [← he]
    exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ (a^k) (A • W y)
  rw [← hPeriod]
  change dist (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • W x))
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (A • W (y+(k:ℝ)))) ≤ _
  refine (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le Δ _ _).trans ?_
  rw [(isometry_smul ℍ A).dist_eq]
  have h := horizontal_dist_le 1 1 (by norm_num) x (y+(k:ℝ))
  change dist (UpperHalfPlane.mk ⟨x*1,1⟩ _) (UpperHalfPlane.mk ⟨(y+(k:ℝ))*1,1⟩ _) ≤ _ at h
  norm_num only [mul_one,abs_one,div_one,one_mul] at h
  refine h.trans ?_
  rw [dist_comm,Real.dist_eq,abs_of_nonneg hRed.1]
  exact hRed.2.le

/-- Two lifts of the same physical projective isometry differ only by sign. -/
theorem sl2_eq_or_eq_neg_of_projective_eq (A B : SL(2, ℝ))
    (h : (QuotientGroup.mk A : PSL2) = QuotientGroup.mk B) :
    B = A ∨ B = -A := by
  have hc : A⁻¹ * B ∈ Subgroup.center SL(2,ℝ) := QuotientGroup.eq.mp h
  obtain ⟨s,hs,hM⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hs' : s^2 = (1:ℝ)^2 := by simpa using hs
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with rfl | rfl
  · have hAB : A⁻¹ * B = 1 := by
      apply Subtype.ext
      rw [← hM]
      ext j k
      simp [Matrix.scalar_apply,Matrix.one_apply]
    left
    calc
      B = A * (A⁻¹ * B) := by group
      _ = A := by rw [hAB,mul_one]
  · have hAB : A⁻¹ * B = -(1:SL(2,ℝ)) := by
      apply Subtype.ext
      rw [← hM]
      change Matrix.scalar (Fin 2) (-1:ℝ) = -(1 : Matrix (Fin 2) (Fin 2) ℝ)
      ext j k
      by_cases h : j = k <;> simp [Matrix.scalar_apply, h]
    right
    calc
      B = A * (A⁻¹ * B) := by group
      _ = -A := by rw [hAB,mul_neg,mul_one]

private theorem labelled_cusp_any_lift_primitive {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (l : SL2Lift (Deck Γ)) (j : Fin n) :
    let A := C.atlas.scaling (C.labels j)
    ∃ a : primitiveParabolics l.group,
      inFrame A a.val = unipotent 1 ∨ inFrame A a.val = -unipotent 1 := by
  intro A
  let b := C.atlas.generator (C.labels j)
  let E : C.lift.group ≃* l.group := C.lift.equivalence.trans l.equivalence.symm
  let a := E b
  have hProj : (QuotientGroup.mk (b : SL(2,ℝ)) : PSL2) = QuotientGroup.mk (a : SL(2,ℝ)) := by
    rw [C.lift.projects,l.projects]
    change (C.lift.equivalence b : PSL2) = (l.equivalence (l.equivalence.symm (C.lift.equivalence b)) : PSL2)
    rw [MulEquiv.apply_symm_apply]
  have hB := atlas_generator_signed_frame C.lift.group C.atlas (C.labels j)
  have hA : inFrame A a = unipotent 1 ∨ inFrame A a = -unipotent 1 := by
    rcases sl2_eq_or_eq_neg_of_projective_eq b a hProj with ha | ha
    · rw [ha]
      exact hB
    · have he : inFrame A (a : SL(2,ℝ)) = -inFrame A b := by
        simp only [ha,inFrame,mul_neg,neg_mul]
      rw [he]
      rcases hB with hb | hb
      · exact Or.inr (congrArg Neg.neg hb)
      · exact Or.inl (by rw [hb,neg_neg])
  have hb := atlas_generator_primitive C.lift.group C.atlas (C.labels j)
  refine ⟨⟨a,?_,?_,?_⟩,hA⟩
  · intro ha
    exact hb.1 (E.injective (ha.trans (map_one E).symm))
  · change |Matrix.trace (a : SL(2,ℝ)).val| = 2
    rw [← trace_inFrame A (a : SL(2,ℝ))]
    exact signed_unipotent_abs_trace _ 1 hA
  · intro c k hk hc
    apply hb.2.2 (E.symm c) k hk
    have he : E.symm c ^ k = E.symm (E b) := by
      simpa only [map_pow,a] using congrArg E.symm hc
    rwa [MulEquiv.symm_apply_apply] at he

/-- The actual unit horocycle of an ordinary finite label lies in the
retained core for any coherent lift of the same original PSL group. -/
theorem actual_labelled_unit_horocycle_mem_retained_core {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] [Fintype (ParabolicCuspClass l.group)]
    (j : Fin n) (z : ℍ) (hz : projection Γ z ∈ cuspUnitHorocycle C j) :
    WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z ∈
      range (WP.V5.Brownian.originalSphereUnitCuspProjection l.group) := by
  obtain ⟨x,hx⟩ := hz
  let A := C.atlas.scaling (C.labels j)
  have hx' : physicalHorocyclePoint l.group A 1 (by norm_num) x =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z :=
    (liftForward_bijective Γ l).injective hx
  obtain ⟨a,ha⟩ := labelled_cusp_any_lift_primitive C l j
  rw [← hx']
  exact original_unit_horocycle_mem_projection_range l.group a A ha x

/-- All points in the actual original leaf horocycle are at distance at
most one from each other, with any chosen coherent lift. -/
theorem actual_labelled_unit_horocycle_dist_le_one {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (j : Fin n)
    (x y : WP.Geometry.HyperbolicModel.OrbitSurface l.group)
    (hx : liftForward Γ l x ∈ cuspUnitHorocycle C j)
    (hy : liftForward Γ l y ∈ cuspUnitHorocycle C j) :
    dist x y ≤ 1 := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  let A := C.atlas.scaling (C.labels j)
  have hX : physicalHorocyclePoint l.group A 1 (by norm_num) u = x :=
    (liftForward_bijective Γ l).injective hu
  have hY : physicalHorocyclePoint l.group A 1 (by norm_num) v = y :=
    (liftForward_bijective Γ l).injective hv
  obtain ⟨a,ha⟩ := labelled_cusp_any_lift_primitive C l j
  rw [← hX,← hY]
  exact actual_unit_horocycle_dist_le_one l.group A a.val ha u v

/-- Passing from BC's distance between actual horocycles to any of
their representatives changes the old quotient distance by at most two.
This gives a uniform error for nearest-visit representatives. -/
theorem actual_labelled_unit_horocycle_proxy_distance_error
    {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (i j : Fin n)
    (x y : WP.Geometry.HyperbolicModel.OrbitSurface l.group)
    (hx : liftForward Γ l x ∈ cuspUnitHorocycle C i)
    (hy : liftForward Γ l y ∈ cuspUnitHorocycle C j) :
    let A := liftForward Γ l ⁻¹' cuspUnitHorocycle C i
    let B := liftForward Γ l ⁻¹' cuspUnitHorocycle C j
    let distances : Set ℝ := {d | ∃ u ∈ A, ∃ v ∈ B, d = dist u v}
    |dist x y - sInf distances| ≤ 2 := by
  intro A B distances
  have hxy : dist x y ∈ distances := ⟨x,hx,y,hy,rfl⟩
  have hBound : BddBelow distances := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,_,v,_,rfl⟩
    exact dist_nonneg
  have hLower : dist x y - 2 ≤ sInf distances := by
    apply le_csInf ⟨dist x y,hxy⟩
    rintro _ ⟨u,hu,v,hv,rfl⟩
    have hFirst := actual_labelled_unit_horocycle_dist_le_one C l i x u hx hu
    have hSecond := actual_labelled_unit_horocycle_dist_le_one C l j v y hv hy
    linarith only [hFirst,hSecond,dist_triangle x u y,dist_triangle u v y]
  rw [abs_of_nonneg (sub_nonneg.mpr (csInf_le hBound hxy))]
  linarith only [hLower]

/-- Read a retained point from any actual finite leaf address, with no
choice of a measurable geometric atlas. The physical label is used only
to verify that the chart point lies on the retained unit horocycle. -/
theorem actual_finite_leaf_rep_mem_retained_core
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (l : SL2Lift (Deck (actualGroup R.geometry.atlas R.geometry.holonomy)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] [Fintype (ParabolicCuspClass l.group)]
    (v : Vertex (.inl t.val)) (hv : IsLeaf (.inl t.val) v) :
    WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
      (finiteLeafHorocycleRepresentative t v.val) ∈
      range (WP.V5.Brownian.originalSphereUnitCuspProjection l.group) := by
  obtain ⟨j,hj⟩ := R.leafLabels.surjective ⟨v,hv⟩
  have hV : (R.leafLabels j).val = v := congrArg Subtype.val hj
  rw [← hV]
  exact actual_labelled_unit_horocycle_mem_retained_core R.cusps l ⟨j.val,by omega⟩ _
    (finiteLeafHorocycleRepresentative_mem_actual t R j)

/-- The actual ordinary BC all-horocycle density and the proximity of the
omitted origin horocycle yield a net of the physical leaf representatives.
The two width-one diameter errors handle the seam and the replacement. -/
theorem actual_finite_leaf_representatives_net
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (l : SL2Lift (Deck (actualGroup R.geometry.atlas R.geometry.holonomy)))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] [Fintype (ParabolicCuspClass l.group)]
    (d e : ℝ) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let T := WP.V5.Brownian.originalSphereUnitCuspProjection l.group
    let H (j : Fin (t.val.1.numLeaves+2))
        (x : WP.Geometry.HyperbolicModel.OrbitSurface l.group) :=
      liftForward Γ l x ∈ cuspUnitHorocycle R.cusps j
    let O : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    (∀ x ∈ range T, ∃ j y, H j y ∧ dist x y ≤ d) →
    (∃ (j : Fin (t.val.1.numLeaves+1)) (x y : WP.Geometry.HyperbolicModel.OrbitSurface l.group),
      H O x ∧ H ⟨j.val,by omega⟩ y ∧ dist x y ≤ e) →
    ∀ x ∈ range T, ∃ j : Fin (t.val.1.numLeaves+1),
      dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
        (finiteLeafHorocycleRepresentative t (R.leafLabels j).val.val)) ≤ d + e + 2 := by
  intro Γ T H O hDensity hNear x hx
  let p (j : Fin (t.val.1.numLeaves+1)) :=
    WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
      (finiteLeafHorocycleRepresentative t (R.leafLabels j).val.val)
  have hp (j : Fin (t.val.1.numLeaves+1)) : H ⟨j.val,by omega⟩ (p j) :=
    finiteLeafHorocycleRepresentative_mem_actual t R j
  obtain ⟨j,y,hy,hxy⟩ := hDensity x hx
  obtain ⟨i,u,v,hu,hv,huv⟩ := hNear
  have he : 0 ≤ e := dist_nonneg.trans huv
  by_cases hj : j = O
  · subst j
    refine ⟨i,?_⟩
    change dist x (p i) ≤ _
    have hyu := actual_labelled_unit_horocycle_dist_le_one R.cusps l O y u hy hu
    have hvp := actual_labelled_unit_horocycle_dist_le_one R.cusps l ⟨i.val,by omega⟩ v (p i) hv (hp i)
    have hTri := dist_triangle x y (p i)
    have hTri' := dist_triangle y u (p i)
    have hTri'' := dist_triangle u v (p i)
    linarith only [hxy,hyu,huv,hvp,hTri,hTri',hTri'']
  · have hlt : j.val < t.val.1.numLeaves+1 := by
      have hj' : j.val ≠ t.val.1.numLeaves+1 := fun heq => hj (Fin.ext heq)
      omega
    let k : Fin (t.val.1.numLeaves+1) := ⟨j.val,hlt⟩
    refine ⟨k,?_⟩
    change dist x (p k) ≤ _
    have hJ : (⟨k.val,by omega⟩ : Fin (t.val.1.numLeaves+2)) = j := Fin.ext rfl
    have hPk : H j (p k) := hJ ▸ hp k
    have hyp := actual_labelled_unit_horocycle_dist_le_one R.cusps l j y (p k) hy hPk
    have hTri := dist_triangle x y (p k)
    linarith only [hxy,hyp,hTri,he]

end WP.V5.Brownian.BC
