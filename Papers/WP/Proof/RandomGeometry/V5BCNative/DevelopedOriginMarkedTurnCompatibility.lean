import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedTurnWeights
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginAlignedVisitPhases

/-! Exact seam and companion-frame identifications used by the
original local angular turns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- The marked ideal site of a directed original seam is the same
actual pole in its two endpoint triangles. -/
theorem finiteOrigin_directed_visit_seam_corner_eq (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val))
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (d : R.cusps.lift.group) (dir : Bool) :
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    (if dir then G (j+1) else G j) = (if dir then H k else H (k+1)) := by
  intro G H
  have h := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  cases dir
  · exact h.1
  · exact h.2.1

/-- The address and corner number of a genuine cubic turn are identified
by its actual finite contour corner tag. -/
theorem finiteOrigin_cubic_corner_tag_identifies (t : StrictFiniteTree 0)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hv : (vertexAngles (.inl t.val) v).isSome) :
    finiteOriginRedVertexCornerTag t v j = finiteOriginRedVertexCornerTag t w k →
    v = w ∧ j = k := by
  intro hTag
  have he := congrArg (Option.map Prod.fst) hTag
  have hV : v.val = w.val := by
    simpa [finiteOriginRedVertexCornerTag,Option.map_map,Function.comp_def] using he
  have hEq := Subtype.ext hV
  subst w
  refine ⟨rfl,?_⟩
  cases hp : v.val with
  | none => simp [vertexAngles,hp] at hv
  | some p =>
    simpa only [finiteOriginRedVertexCornerTag,hp,hv,ite_true,Option.map_some,
      Option.some.injEq,Prod.mk.injEq,true_and] using hTag

/-- Two root lifts marked by the same actual companion site give the
same physical circle center and radius in the fixed source frame. -/
theorem finiteOrigin_marked_arc_circle_same_companion_site (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ ε η : R.cusps.lift.group)
    (q : ℂ) (hq : ‖q‖ = 1) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let U := P⁻¹*(η:SL(2,ℝ))
    let B := T*S⁻¹
    let C := U*S⁻¹
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U) q = Complex.I →
    B 1 0 ≠ 0 → C 1 0 ≠ 0 →
    redArcPhysicalCenter B = redArcPhysicalCenter C ∧ |B 1 0| = |C 1 0| := by
  intro P S T U B C hT hU hB hC
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R ε η q hq hT hU
  have hH (y : ℍ) : (B • y).im = (C • y).im := by
    have he : T • (S⁻¹ • y) = (n:ℝ) +ᵥ (U • (S⁻¹ • y)) := hn _
    rw [show B • y = T • (S⁻¹ • y) from mul_smul _ _ _,
      show C • y = U • (S⁻¹ • y) from mul_smul _ _ _,he,UpperHalfPlane.vadd_im]
  obtain ⟨hPole,hDecoration⟩ := originKleinPole_eq_of_scaled_height B C one_pos
    (fun y => congrArg (1/·) (hH y).symm)
  have hCenter : redArcPhysicalCenter B = redArcPhysicalCenter C := by
    have hA := congrArg (fun a : ℂ => a.re/(1-a.im)) hPole
    change (originKleinPole B).re/(1-(originKleinPole B).im) =
      (originKleinPole C).re/(1-(originKleinPole C).im) at hA
    rw [originPole_abscissa_of_lower_ne B hB,originPole_abscissa_of_lower_ne C hC] at hA
    exact hA
  let Q (A : SL(2,ℝ)) := (A 1 0)^2+(A 1 1)^2
  have hQB : 0 < Q B := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hB) (sq_nonneg _)
  have hQC : 0 < Q C := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hC) (sq_nonneg _)
  have hRecip : (2:ℝ)/Q C = 2/Q B := by
    change 2/Q C = 1*(2/Q B) at hDecoration
    simpa only [one_mul] using hDecoration
  have hQ : Q B = Q C := by
    have h := (div_eq_div_iff hQC.ne' hQB.ne').mp hRecip
    linarith only [h]
  have hIm : ((B 1 1)^2-(B 1 0)^2)/Q B = ((C 1 1)^2-(C 1 0)^2)/Q C :=
    congrArg Complex.im hPole
  rw [←hQ] at hIm
  have hDif := mul_right_cancel₀ hQB.ne' ((div_eq_div_iff hQB.ne' hQB.ne').mp hIm)
  have hSq : (B 1 0)^2 = (C 1 0)^2 := by
    dsimp only [Q] at hQ
    linarith only [hQ,hDif]
  refine ⟨hCenter,(sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp ?_⟩
  simpa only [sq_abs] using hSq

/-- The absolute angle at any physical abscissa, including an ideal
endpoint, is independent of the actual companion's chosen period. -/
theorem finiteOrigin_marked_arc_angle_same_companion_site_at_abscissa (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ ε η : R.cusps.lift.group)
    (q : ℂ) (hq : ‖q‖ = 1) (x : ℝ) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let U := P⁻¹*(η:SL(2,ℝ))
    let B := T*S⁻¹
    let C := U*S⁻¹
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U) q = Complex.I →
    B 1 0 ≠ 0 → C 1 0 ≠ 0 → finiteOriginMarkedArcAngle B x = finiteOriginMarkedArcAngle C x := by
  intro P S T U B C hT hU hB hC
  obtain ⟨hCenter,hRadius⟩ := finiteOrigin_marked_arc_circle_same_companion_site t R δ ε η
    q hq hT hU hB hC
  unfold finiteOriginMarkedArcAngle
  rw [show redArcPhysicalCenter B = redArcPhysicalCenter C from hCenter,
    show |B 1 0| = |C 1 0| from hRadius]

/-- The genuine horizontal center of a physical circle is determined
by the coheight face, so changing its companion marked lift by a
horizontal translation leaves the local absolute angle unchanged. -/
theorem finiteOrigin_marked_arc_angle_same_companion_site (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ ε η : R.cusps.lift.group)
    (q : ℂ) (hq : ‖q‖ = 1) (z : ℍ) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let U := P⁻¹*(η:SL(2,ℝ))
    let B := T*S⁻¹
    let C := U*S⁻¹
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U) q = Complex.I →
    B 1 0 ≠ 0 → C 1 0 ≠ 0 → (B • (S • z)).im = (S • z).im →
    finiteOriginMarkedArcAngle B (finiteOriginKleinRootAbscissa S (klein z)) =
      finiteOriginMarkedArcAngle C (finiteOriginKleinRootAbscissa S (klein z)) := by
  intro P S T U B C hT hU hB hC _
  exact finiteOrigin_marked_arc_angle_same_companion_site_at_abscissa t R δ ε η q hq
    (finiteOriginKleinRootAbscissa S (klein z)) hT hU hB hC

/-- The actual cubic angular weights use the incoming and outgoing
physical circles with arbitrary correctly marked companion visits.
The three companions on either side may use their own periods. -/
theorem actual_finite_cubic_arc_turn_weights_with_companions (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ) (hv : vertexAngles (.inl t.val) v = some ab)
    (d : R.cusps.lift.group) (y : ℍ) (hy : finiteOriginKleinDualCenter t R (v,d) = klein y)
    (δ ε η : Fin 3 → R.cusps.lift.group) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S (e : R.cusps.lift.group) := P⁻¹*(e:SL(2,ℝ))
    let marked (e : R.cusps.lift.group) (j : Fin 3) :=
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S e)) (G j) = Complex.I
    let θ (e f : R.cusps.lift.group) :=
      finiteOriginMarkedArcAngle (S f*(S e)⁻¹) (finiteOriginKleinRootAbscissa (S e) (klein y))
    (∀ j, marked (δ j) j) → (∀ j, marked (ε j) (j+1)) → (∀ j, marked (η j) (j+2)) →
    (∀ j, θ (δ j) (ε j)-θ (δ j) (η j) ∈ Ioo (0:ℝ) Real.pi) ∧
      (∑ j : Fin 3, (θ (δ j) (ε j)-θ (δ j) (η j))) = Real.pi := by
  intro P G S marked θ hδ hε hη
  let Δ := R.cusps.lift.group
  have hNorm (j : Fin 3) : ‖G j‖ = 1 := finiteOriginKleinTileCorner_norm t R (v,d) j
  have hClosed (j : Fin 3) : G j ∈ Metric.closedBall (0:ℂ) 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (hNorm j).le
  have hNe (j : Fin 3) : G j ≠ G (j+1) ∧ G j ≠ G (j+2) := by
    have h := finiteOriginKleinTileCorner_orient_pos t R (v,d) j
    change 0 < orient (G j) (G (j+1)) (G (j+2)) at h
    constructor
    · intro he
      rw [he,orient] at h
      simp [cross] at h
    · intro he
      rw [he,orient] at h
      simp [cross] at h
  have hEdge (a b : Δ) (i j : Fin 3) (hne : G i ≠ G j)
      (ha : marked a i) (hb : marked b j) :
      let B := S b*(S a)⁻¹
      B 1 0 ≠ 0 ∧ (B • (S a • y)).im = (S a • y).im := by
    intro B
    have hS : B*S a = S b := by dsimp only [B]; group
    have hNZ : B 1 0 ≠ 0 := by
      intro h
      have hI := (kleinAction_I_iff_lower_zero B).mpr h
      have he : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S b)) (G i) = Complex.I := by
        rw [←hS,slKleinAction_mul_closed _ _ (hClosed i),show
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S a)) (G i) = Complex.I from ha,hI]
      exact hne (kleinAction_injOn_closedDisk _ (hClosed i) (hClosed j) (he.trans hb.symm))
    have hFront (e : Δ) (k : Fin 3) (he : marked e k) :
        S e • y ∈ originHeightCell Δ P :=
      (finiteOrigin_actual_red_frontier_iff_deck_tie t R (S e • y)).mp
        (actual_finite_marked_cubic_corner_strict_in_out t R hN v ab hv d e k y hy he).1 |>.1
    have hDeck (a b : Δ) : inFrame P ((b*a⁻¹:Δ):SL(2,ℝ)) = S b*(S a)⁻¹ := by
      simp only [inFrame,S,mul_inv_rev,inv_inv,Subgroup.coe_mul,Subgroup.coe_inv]
      group
    have hAct (a b : Δ) : (S b*(S a)⁻¹) • (S a • y) = S b • y := by
      rw [mul_smul,inv_smul_smul]
    refine ⟨hNZ,?_⟩
    have ha₀ := hFront a i ha (b*a⁻¹)
    have hb₀ := hFront b j hb (a*b⁻¹)
    rw [hDeck,hAct] at ha₀ hb₀
    change ((S b*(S a)⁻¹) • (S a • y)).im = (S a • y).im
    rw [hAct]
    exact le_antisymm ha₀ hb₀
  have hεEq (j : Fin 3) : θ (δ j) (ε j) = θ (δ j) (δ (j+1)) := by
    have h₀ := hEdge (δ j) (ε j) j (j+1) (hNe j).1 (hδ j) (hε j)
    have h₁ := hEdge (δ j) (δ (j+1)) j (j+1) (hNe j).1 (hδ j) (hδ (j+1))
    exact finiteOrigin_marked_arc_angle_same_companion_site t R (δ j) (ε j) (δ (j+1))
      (G (j+1)) (hNorm _) y (hε j) (hδ (j+1)) h₀.1 h₁.1 h₀.2
  have hηEq (j : Fin 3) : θ (δ j) (η j) = θ (δ j) (δ (j+2)) := by
    have h₀ := hEdge (δ j) (η j) j (j+2) (hNe j).2 (hδ j) (hη j)
    have h₁ := hEdge (δ j) (δ (j+2)) j (j+2) (hNe j).2 (hδ j) (hδ (j+2))
    exact finiteOrigin_marked_arc_angle_same_companion_site t R (δ j) (η j) (δ (j+2))
      (G (j+2)) (hNorm _) y (hη j) (hδ (j+2)) h₀.1 h₁.1 h₀.2
  simp only [hεEq,hηEq]
  exact actual_finite_cubic_marked_arc_turn_weights t R hN v ab hv d y hy δ hδ

end WP.V5.Brownian.BC
