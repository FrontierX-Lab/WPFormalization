import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRetainedCuspNearest
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! The original three-site locus lies in a bounded part of the actual quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Task2.CriticalMoving

namespace WP.V5.Brownian.BC

/-- A deck lift of the original decorated cusp attaining smallest reciprocal height. -/
def ActualOriginNearest (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (z : ℍ) (a : Γ) : Prop :=
  ∀ b : Γ, 1 / ((P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) • z).im ≤
    1 / ((P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ))) • z).im

/-- A point with three distinct ideal poles among its closest original sites. -/
def ActualOriginThreeNearest (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) (z : ℍ) : Prop :=
  let u (a : Γ) := originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)))
  ∃ a b c : Γ, ActualOriginNearest Γ P z a ∧ ActualOriginNearest Γ P z b ∧
    ActualOriginNearest Γ P z c ∧ u a ≠ u b ∧ u a ≠ u c ∧ u b ≠ u c

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Above the physical origin height one, every nearest original site has
the origin ideal pole. -/
theorem actual_origin_cusp_only_origin_nearest_high (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) (hz : 1 < z.im) (a : Γ) (ha : ActualOriginNearest Γ P (P • z) a) :
    originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) = originKleinPole P⁻¹ := by
  let M := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let N := M * P
  let : DiscreteTopology (conjugatedGroup Γ P) := conjugatedGroup_discrete Γ P
  have hSize := signed_unit_shimizu (conjugatedGroup Γ P) _ _
    (inFrame_mem Γ P p p.property) (inFrame_mem Γ P (a⁻¹ : Γ) (a⁻¹).property) hP
  change N 1 0 = 0 ∨ 1 ≤ |N 1 0| at hSize
  rcases hSize with h0 | hL
  · have hFrame : inFrame P (a⁻¹ : Γ) 1 0 = 0 := h0
    obtain ⟨m,hm⟩ := upper_in_frame_is_power Γ P p (a⁻¹ : Γ) hp hP hFrame
    simpa only [Subgroup.coe_one,mul_one] using
      actual_origin_pole_eq_of_left_cusp_period Γ P p hP 1 (a⁻¹ : Γ) m (by simpa using hm)
  · have hNz : N 1 0 ≠ 0 := by
      intro h0
      rw [h0,abs_zero] at hL
      linarith
    have hQ : 1 ≤ (N 1 0)^2 := by nlinarith only [sq_abs (N 1 0),abs_nonneg (N 1 0),hL]
    have hR := actual_origin_relative_reciprocal_height Γ P P a z hNz
    change 1 / (M • (P • z)).im =
      (N 1 0)^2 * ((z.re - -(N 1 1 / N 1 0))^2 + z.im^2) / z.im at hR
    have hA := ha 1
    change 1 / (M • (P • z)).im ≤
      1 / ((P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ))) • (P • z)).im at hA
    rw [hR,inv_one,Subgroup.coe_one,mul_one,inv_smul_smul] at hA
    have hB := (div_le_div_iff_of_pos_right z.im_pos).mp hA
    have hLow := le_mul_of_one_le_left
      (add_nonneg (sq_nonneg (z.re - -(N 1 1 / N 1 0))) (sq_nonneg z.im)) hQ
    nlinarith only [hB,hLow,sq_nonneg (z.re - -(N 1 1 / N 1 0)),
      mul_pos (sub_pos.mpr hz) (add_pos z.im_pos zero_lt_one)]

/-- Every actual labelled cusp excludes three distinct nearest sites above
some finite height, including when the label is the distinguished origin. -/
theorem actual_labelled_cusp_no_three_nearest_high {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (i j : Fin n) :
    let P := S.atlas.scaling (S.labels i)
    let Q := S.atlas.scaling (S.labels j)
    ∃ H : ℝ, 0 < H ∧ ∀ z : ℍ, H < z.im → ¬ ActualOriginThreeNearest S.lift.group P (Q • z) := by
  let _ : DiscreteTopology S.lift.group := S.discrete
  let _ : IsCancelSMul S.lift.group ℍ := S.free
  intro P Q
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  have hp := atlas_generator_primitive S.lift.group S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame S.lift.group S.atlas (S.labels i)
  by_cases hij : i = j
  · subst j
    refine ⟨1,one_pos,?_⟩
    rintro z hz ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    exact hab ((actual_origin_cusp_only_origin_nearest_high S.lift.group P p hp hP z hz a ha).trans
      (actual_origin_cusp_only_origin_nearest_high S.lift.group P p hp hP z hz b hb).symm)
  · have hQ := atlas_generator_signed_frame S.lift.group S.atlas (S.labels j)
    have hD := actual_labelled_retained_relative_entry_ne_zero S i j hij
    obtain ⟨H,hH,hNo⟩ :=
      actual_retained_cusp_no_three_nearest_poles_high S.lift.group P Q p f hp hP hQ hD
    refine ⟨H,hH,?_⟩
    rintro z hz ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
    exact (hNo z hz.le a b c ha hb hc).elim hab (fun h => h.elim hac hbc)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Three-site centers are preserved by the actual marked deck action. -/
theorem actual_origin_three_nearest_deck (P : SL(2, ℝ)) (z : ℍ) (g : Γ)
    (hz : ActualOriginThreeNearest Γ P z) : ActualOriginThreeNearest Γ P (g • z) := by
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let G := (g : SL(2, ℝ))
  have hFrame (a : Γ) : M (g * a) = M a * G⁻¹ := by
    simp only [M,G,mul_inv_rev,Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc]
  have hAct (a : Γ) : M (g * a) • (g • z) = M a • z := by
    change M (g * a) • (G • z) = _
    rw [hFrame,mul_smul,inv_smul_smul]
  have hNearest (a : Γ) (ha : ActualOriginNearest Γ P z a) :
      ActualOriginNearest Γ P (g • z) (g * a) := by
    intro b
    have hb := ha (g⁻¹ * b)
    change 1 / (M a • z).im ≤ 1 / (M (g⁻¹ * b) • z).im at hb
    rw [←hAct a,←hAct (g⁻¹ * b)] at hb
    simpa only [mul_inv_cancel_left] using hb
  have hPole (a b : Γ) (hab : originKleinPole (M a) ≠ originKleinPole (M b)) :
      originKleinPole (M (g * a)) ≠ originKleinPole (M (g * b)) := by
    intro he
    rw [hFrame,hFrame] at he
    apply hab
    have h := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G⁻¹)) he
    rw [←originKleinPole_precompose,←originKleinPole_precompose,inv_inv,
      inv_mul_cancel_right,inv_mul_cancel_right] at h
    exact h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := hz
  exact ⟨g*a,g*b,g*c,hNearest a ha,hNearest b hb,hNearest c hc,
    hPole a b hab,hPole a c hac,hPole b c hbc⟩

set_option maxHeartbeats 2300000 in
-- The atlas computation carries the dependent original cusp height and label at each tail.
/-- The actual atlas proves that every original three-site center has a
deck-equivalent lift in a single compact hyperbolic ball. -/
theorem actual_labelled_three_nearest_compact_representatives {Δ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Δ n) (i : Fin n) :
    let P := S.atlas.scaling (S.labels i)
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, ActualOriginThreeNearest S.lift.group P z →
      ∃ g : S.lift.group, g • z ∈ closedBall UpperHalfPlane.I R ∧
        ActualOriginThreeNearest S.lift.group P (g • z) := by
  classical
  intro P
  let Γ := S.lift.group
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  let C := S.atlas
  let π := OrbitSurface.projection Γ
  choose H hH hHigh using fun j : Fin n => actual_labelled_cusp_no_three_nearest_high S i j
  let strip (j : Fin n) : Set ℍ :=
    (cuspCoordinates (C.scaling (S.labels j))).symm ''
      (Icc (0 : ℝ) 1 ×ˢ Icc (Real.log (C.height (S.labels j))) (Real.log (H j)))
  let B := C.core ∪ ⋃ j : Fin n, π '' strip j
  have hStrip (j : Fin n) : IsCompact (strip j) :=
    (isCompact_Icc.prod isCompact_Icc).image (cuspCoordinates _).symm.continuous
  have hB : IsCompact B := C.compact_core.union
    (isCompact_iUnion (fun j => (hStrip j).image (OrbitSurface.continuous_projection Γ)))
  obtain ⟨R,hR,hBound⟩ := hB.isBounded.subset_closedBall_lt 0 (π UpperHalfPlane.I)
  refine ⟨R,hR,?_⟩
  intro z hz
  have hzB : π z ∈ B := by
    by_cases hzCore : π z ∈ C.core
    · exact Or.inl hzCore
    have hx : π z ∈ univ \ C.core := ⟨mem_univ _,hzCore⟩
    rw [C.exterior] at hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    let k := S.labels.symm j
    have hk : S.labels k = j := S.labels.apply_symm_apply _
    obtain ⟨w,hw⟩ := hj
    let Q := C.scaling j
    let u := Cusps.upperPoint w.val.1 ⟨w.val.2, (C.height_pos j).trans w.property.2⟩
    change π (Q • u) = π z at hw
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ z (Q • u)).mp hw.symm
    have hMove : g • z = Q • u := hg
    have hCent := actual_origin_three_nearest_deck Γ P z g hz
    rw [hMove] at hCent
    have hLow : u.im ≤ H k := by
      by_contra! h
      apply hHigh k u h
      rwa [hk]
    apply Or.inr
    apply mem_iUnion.mpr
    refine ⟨k,⟨Q • u,?_ ,hw⟩⟩
    refine ⟨cuspCoordinates (C.scaling (S.labels k)) (Q • u),?_ ,
      (cuspCoordinates (C.scaling (S.labels k))).symm_apply_apply _⟩
    rw [hk]
    change (Q⁻¹ • (Q • u)).re ∈ Icc 0 1 ∧
      Real.log (Q⁻¹ • (Q • u)).im ∈ Icc (Real.log (C.height j)) (Real.log (H k))
    rw [inv_smul_smul]
    have hRe : u.re = w.val.1 := by simp [u,Cusps.upperPoint]
    have hIm : u.im = w.val.2 := by simp [u,Cusps.upperPoint]
    exact ⟨⟨hRe ▸ w.property.1.1,hRe ▸ w.property.1.2.le⟩,
      Real.log_le_log (C.height_pos j) (hIm ▸ w.property.2.le),
      Real.log_le_log u.im_pos hLow⟩
  have hzBall := hBound hzB
  rw [←OrbitSurface.image_closedBall_projection Γ UpperHalfPlane.I R] at hzBall
  obtain ⟨w,hw,he⟩ := hzBall
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp he.symm
  have hMove : g • z = w := hg
  exact ⟨g,hMove ▸ hw,actual_origin_three_nearest_deck Γ P z g hz⟩

end WP.V5.Brownian.BC
