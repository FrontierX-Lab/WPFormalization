import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitEndpointCoordinate
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedRedVisitMass
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIdealRedAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedOrdinaryArcs

/-! Absolute angles at the exact finite and ideal endpoints of actual
marked red visits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.RetainedSides

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- A complete red visit integrates the difference of these absolute
angles, read from its actual relative root frame and abscissa. -/
def finiteOriginMarkedArcAngle (B : SL(2,ℝ)) (x : ℝ) : ℝ :=
  redArcAbscissaAngle (redArcPhysicalCenter B) (1/|B 1 0|) x

/-- A finite lift of a genuine endpoint has exactly the arctangent
angle of the same marked relative circle. -/
theorem finiteOrigin_marked_arc_angle_at_finite_tie (A B : SL(2,ℝ)) (hB : B 1 0 ≠ 0) (y : ℍ)
    (hTie : (B • (A • y)).im = (A • y).im) :
    finiteOriginMarkedArcAngle B (finiteOriginKleinRootAbscissa A (klein y)) =
      redArcEndpointAngle (redArcPhysicalCenter B) (A • y) := by
  rw [finiteOriginKleinRootAbscissa_finite,finiteOriginMarkedArcAngle]
  exact (redArcEndpointAngle_eq_abscissa (redArcPhysicalCenter B) (1/|B 1 0|)
    (one_div_pos.mpr (abs_pos.mpr hB)) _ (redArc_circle_eq_of_actual_height_tie B hB _ hTie)).symm

/-- The actual marked ideal end of an actual red ray has signed
absolute angle ±π/2, according to its actual incoming/outgoing order. -/
theorem finiteOrigin_marked_arc_angle_at_actual_ideal
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (y : ℍ) (p : ℂ) (hp : ‖p‖ = 1)
    (A B : SL(2,ℝ)) (hB : B 1 0 ≠ 0)
    (hRed : ∀ z : ℍ, klein z ∈ segment ℝ (klein y) p →
      A • z ∈ frontier (originHeightCell R.cusps.lift.group (finiteOriginUnitFrame t R)))
    (hTie : ∀ z : ℍ, klein z ∈ segment ℝ (klein y) p → (B • (A • z)).im = (A • z).im) :
    let r := finiteOriginKleinRootAbscissa A p
    ((A • y).re < r → finiteOriginMarkedArcAngle B r = Real.pi/2) ∧
    (r < (A • y).re → finiteOriginMarkedArcAngle B r = -(Real.pi/2)) := by
  intro r
  let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) p
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hI : q ≠ Complex.I := (finiteOrigin_root_red_ray_abscissas_under_frame t R y p hp A hRed).1
  have hP : p ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hp.le
  have hQ : ‖q‖ = 1 := by
    have hBound : ‖q‖ ≤ 1 := by
      have h := kleinAction_maps_closedDisk g hP
      simpa only [mem_closedBall,dist_zero_right] using h
    refine le_antisymm hBound ?_
    by_contra! h
    let z := kleinHomeomorph.symm ⟨q,by simpa only [mem_ball,dist_zero_right] using h⟩
    have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    have hIn : klein (A⁻¹ • z) ∈ closedBall (0:ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (klein_norm_lt_one _).le
    have hE : kleinAction g (klein (A⁻¹ • z)) = kleinAction g p := by
      rw [show kleinAction g (klein (A⁻¹ • z)) = klein (A • (A⁻¹ • z)) from kleinAction_klein g _,
        smul_inv_smul,hz]
    have heq := kleinAction_injOn_closedDisk g hIn hP hE
    exact (klein_norm_lt_one (A⁻¹ • z)).ne (heq ▸ hp)
  have hArc (z : ℍ) (hz : klein z ∈ segment ℝ (klein (A • y)) q) :
      (z.re-redArcPhysicalCenter B)^2+z.im^2 = (1/|B 1 0|)^2 := by
    have h := kleinAction_mem_segment_iff g (klein y) p (klein (A⁻¹ • z))
      (klein_norm_lt_one _).le hp.le (klein_norm_lt_one _).le
    rw [kleinAction_klein,kleinAction_klein] at h
    change klein (A • (A⁻¹ • z)) ∈ segment ℝ (klein (A • y)) q ↔ _ at h
    rw [smul_inv_smul] at h
    have he := hTie (A⁻¹ • z) (h.mp hz)
    rw [smul_inv_smul] at he
    exact redArc_circle_eq_of_actual_height_tie B hB z he
  exact redArc_ideal_ray_endpoint_angle (A • y) q hQ hI (redArcPhysicalCenter B) (1/|B 1 0|)
    (one_div_pos.mpr (abs_pos.mpr hB)) hArc

/-- At either finite endpoint of an actual ordinary seam, both genuine
marked visits have the precise absolute angle used by the cubic turn. -/
theorem actual_finite_ordinary_marked_visit_corner_angles (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : R.cusps.lift.group) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let B := T*S⁻¹
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    ∀ y : ℍ, (finiteOriginKleinDualCenter t R (v,d) = klein y ∨
        finiteOriginKleinDualCenter t R (w,d) = klein y) →
      finiteOriginMarkedArcAngle B (finiteOriginKleinRootAbscissa S (klein y)) =
          redArcEndpointAngle (redArcPhysicalCenter B) (S • y) ∧
      finiteOriginMarkedArcAngle B⁻¹ (finiteOriginKleinRootAbscissa T (klein y)) =
          redArcEndpointAngle (redArcPhysicalCenter B⁻¹) (T • y) := by
  intro P G S T B hS hT y hy
  obtain ⟨hB,hArc⟩ := actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε hS hT
  have hB' : B⁻¹ 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hB
  have hZ : klein y ∈ segment ℝ (finiteOriginKleinDualCenter t R (v,d))
      (finiteOriginKleinDualCenter t R (w,d)) := by
    rcases hy with h | h
    · rw [←h]
      exact left_mem_segment ℝ _ _
    · rw [←h]
      exact right_mem_segment ℝ _ _
  have h := (hArc y hZ).2.2
  have hST : B • (S • y) = T • y := by
    dsimp only [B]
    rw [mul_smul,inv_smul_smul]
  refine ⟨finiteOrigin_marked_arc_angle_at_finite_tie S B hB y h,
    finiteOrigin_marked_arc_angle_at_finite_tie T B⁻¹ hB' y ?_⟩
  rw [←hST,inv_smul_smul]
  exact h.symm

/-- At the actual ideal endpoint of either visit to a folded leaf, the
absolute angle is positive at its upper endpoint and negative at its
lower endpoint, independently of the original interval's shift. -/
theorem actual_finite_ordinary_marked_visit_ideal_angles (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d δ ε : R.cusps.lift.group) (y : ℍ) (p : ℂ) (hp : ‖p‖ = 1)
    (hEnd : (finiteOriginKleinDualCenter t R (v,d) = klein y ∧ finiteOriginKleinDualCenter t R (w,d) = p) ∨
      (finiteOriginKleinDualCenter t R (v,d) = p ∧ finiteOriginKleinDualCenter t R (w,d) = klein y)) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let B := T*S⁻¹
    let r := finiteOriginKleinRootAbscissa S p
    let s := finiteOriginKleinRootAbscissa T p
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
    (((S • y).re < r → finiteOriginMarkedArcAngle B r = Real.pi/2) ∧
      (r < (S • y).re → finiteOriginMarkedArcAngle B r = -(Real.pi/2))) ∧
    (((T • y).re < s → finiteOriginMarkedArcAngle B⁻¹ s = Real.pi/2) ∧
      (s < (T • y).re → finiteOriginMarkedArcAngle B⁻¹ s = -(Real.pi/2))) := by
  intro P G S T B r s hS hT
  obtain ⟨hB,hArc⟩ := actual_finite_ordinary_seam_marked_root_red_arc t R hN v w j k hSide d δ ε hS hT
  have hB' : B⁻¹ 1 0 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    exact neg_ne_zero.mpr hB
  have hE (z : ℍ) (hz : klein z ∈ segment ℝ (klein y) p) :
      klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (v,d))
        (finiteOriginKleinDualCenter t R (w,d)) := by
    rcases hEnd with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rwa [ha,hb]
    · rwa [ha,hb,segment_symm]
  have hST (z : ℍ) : B • (S • z) = T • z := by
    dsimp only [B]
    rw [mul_smul,inv_smul_smul]
  refine ⟨finiteOrigin_marked_arc_angle_at_actual_ideal t R y p hp S B hB
    (fun z hz => (hArc z (hE z hz)).1) (fun z hz => (hArc z (hE z hz)).2.2),?_⟩
  apply finiteOrigin_marked_arc_angle_at_actual_ideal t R y p hp T B⁻¹ hB'
    (fun z hz => (hArc z (hE z hz)).2.1)
  intro z hz
  have h := (hArc z (hE z hz)).2.2
  rw [←hST z,inv_smul_smul]
  exact h.symm

end WP.V5.Brownian.BC
