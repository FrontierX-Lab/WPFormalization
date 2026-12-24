import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeOriginCornerWords
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPModelCubicLambda
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeUnitLogLambdaTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutCuspLambda
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasTiles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSeamCorners
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalCubic
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.AngleTransport

/-! The physical trace of the named origin words returns the original cubic model
lambda in each actual strict parameter, with its exact common cusp gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicGaussBonnet
open Set Metric

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead SideDevelopment FiniteForestCoding OriginLevelDictionary
open CyclicReroot

private theorem horizontal_commute (r : ℝ) :
    Commute (originHorizontalTranslation r) (originHorizontalTranslation 1) := by
  change originHorizontalTranslation r * originHorizontalTranslation 1 =
    originHorizontalTranslation 1 * originHorizontalTranslation r
  rw [←originHorizontalTranslation_add,←originHorizontalTranslation_add,add_comm]

private theorem scaled_horizontal_commute (a r : ℝ) :
    Commute ((project (diagonal a))⁻¹ * originHorizontalTranslation r *
      project (diagonal a)) (project (unipotent 1)) := by
  have h : (project (diagonal a))⁻¹ * originHorizontalTranslation r * project (diagonal a) =
      originHorizontalTranslation ((Real.exp (a / 2))⁻¹ ^ 2 * r) := by
    change (project (diagonal a))⁻¹ * project (unipotent r) * project (diagonal a) =
      project (unipotent ((Real.exp (a / 2))⁻¹ ^ 2 * r))
    simpa only [map_mul,map_inv] using
      congrArg project (diagonal_inverse_conjugate_unipotent a r)
  rw [h]
  exact horizontal_commute _

private theorem model_corner_normalizes {s : Shape} {x y : Coordinates s}
    (hx : StrictAdmissible 0 s x) (hy : StrictAdmissible 0 s y)
    [Fintype (Vertex (.inl ⟨s, x⟩))] [Fintype (Vertex (.inl ⟨s, y⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩)
    (v : Vertex (.inl ⟨s, y⟩)) (j : Fin 3) (d : FreeGroup (LeafIndex s)) (r : ℝ)
    (hCorner : (finiteRawOriginCornerFrame T.val.geometry.atlas v j)⁻¹ *
      openingFoldHom T.val.geometry.atlas 0
        (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, y⟩) d) *
        finiteRawOriginCornerFrame T.val.geometry.atlas (rootVertex (.inl ⟨s, y⟩)) 0 =
          originHorizontalTranslation r) :
    let i := Fin.last (s.numLeaves + 1)
    let w := d * actualFiniteShapePeripheralWord R.val i * d⁻¹
    let B := actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) w
    let U := finiteOriginKleinChart ⟨⟨s, y⟩, hy⟩ T.val v
    let M := actualFiniteWPModelCuspRow (vertexLambdas (.inl ⟨s, y⟩) v)
      (finiteOriginScale ⟨s, y⟩) j * U⁻¹
    project M * project B * (project M)⁻¹ = project (unipotent 1) := by
  intro i w B U M
  let D := T.val.geometry.atlas
  let L := vertexLambdas (.inl (⟨s, y⟩ : FiniteTree)) v
  let S := finiteOriginScale (⟨s, y⟩ : FiniteTree)
  let A := project (diagonal (Real.log S))
  let F₀ := finiteRawOriginCornerFrame D (rootVertex (.inl ⟨s, y⟩)) 0
  let F := finiteRawOriginCornerFrame D v j
  let N := actualFiniteShapeUnitCuspAxialRow T.val i d 1
  let g := T.val.cusps.lift.equivalence.symm (actualFiniteShapeWordEquiv y T.val d)
  let G := openingFoldHom D 0 (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, y⟩) d)
  have hS : 0 < S := actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩
  have hL (k : Fin 3) : 0 < L k := vertexLambdas_positive (.inl (⟨s, y⟩ : FiniteTree)) hy v k
  have hH : 0 < cubicOriginHeight L j := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  have hU : project U = D.chart v := finiteOriginKleinChart_mk ⟨⟨s, y⟩, hy⟩ T.val v
  have hP : project M = (F*A)⁻¹ := by
    have hRot : project (sideFrameSL j * diagonal (Real.log (cubicOriginHeight L j))) =
        rawOriginCornerFrame L j := by
      rw [rawOriginCornerFrame,cubicOriginFrame_eq_sideFrame]
      exact project.map_mul _ _
    change project ((sideFrameSL j * diagonal (Real.log (S * cubicOriginHeight L j)))⁻¹ *
      U⁻¹) = _
    rw [Real.log_mul hS.ne' hH.ne',add_comm,diagonal_add,←mul_assoc (sideFrameSL j)]
    simp only [map_mul,map_inv,hU]
    change (project (sideFrameSL j) * project (diagonal (Real.log (cubicOriginHeight L j))) *
      A)⁻¹ * (D.chart v)⁻¹ = _
    rw [←project.map_mul,hRot]
    change (rawOriginCornerFrame L j * A)⁻¹ * (D.chart v)⁻¹ =
      (D.chart v * rawOriginCornerFrame L j * A)⁻¹
    group
  have hG : project (g : SL(2, ℝ)) = G := by
    change (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = _
    rw [T.val.cusps.lift.projects]
    change ((T.val.cusps.lift.equivalence g) : PSL2) = G
    rw [show T.val.cusps.lift.equivalence g = actualFiniteShapeWordEquiv y T.val d from
      T.val.cusps.lift.equivalence.apply_symm_apply _]
    rfl
  have hN : project N = (F₀*A)⁻¹ * G⁻¹ := by
    change project ((T.val.cusps.atlas.scaling (T.val.cusps.labels i))⁻¹ *
      ((g⁻¹ : T.val.cusps.lift.group) : SL(2, ℝ)) * 1) = _
    rw [show T.val.cusps.atlas.scaling (T.val.cusps.labels i) =
      finiteOriginUnitRootFrameSL ⟨⟨s, y⟩, hy⟩ from T.property.2]
    simp only [map_mul,map_inv,mul_one,Subgroup.coe_inv,hG,finiteOriginUnitRootFrameSL]
    rw [← project.map_mul]
    change (project (finiteOriginRawRootFrameSL ⟨⟨s, y⟩, hy⟩ *
      diagonal (Real.log S)))⁻¹ * G⁻¹ = _
    rw [map_mul,show project (finiteOriginRawRootFrameSL ⟨⟨s, y⟩, hy⟩) = F₀ from
      finite_origin_raw_root_frame_projects ⟨⟨s, y⟩, hy⟩ D]
  have hNorm : project N * project B * (project N)⁻¹ = project (unipotent 1) := by
    simpa only [inv_one,one_mul,mul_one] using
      actual_finite_shape_unit_cusp_axial_row_normalizes hx hy R T i d 1
  have hRelative : project M * (project N)⁻¹ =
      A⁻¹ * originHorizontalTranslation r * A := by
    rw [hP,hN,←hCorner]
    change (F*A)⁻¹ * ((F₀*A)⁻¹ * G⁻¹)⁻¹ = A⁻¹ * (F⁻¹ * G * F₀) * A
    group
  have hComm : Commute (project M * (project N)⁻¹) (project (unipotent 1)) := by
    rw [hRelative]
    exact scaled_horizontal_commute _ _
  calc
    _ = (project M * (project N)⁻¹) * (project N * project B * (project N)⁻¹) *
        (project M * (project N)⁻¹)⁻¹ := by group
    _ = _ := by rw [hNorm,hComm.eq,mul_assoc,mul_inv_cancel,mul_one]

private theorem actual_origin_unit_rows_same_pole (M N : SL(2, ℝ)) (d : PSL2)
    (hM : project M * d * (project M)⁻¹ = project (unipotent 1))
    (hN : project N * d * (project N)⁻¹ = project (unipotent 1)) :
    originKleinPole M = originKleinPole N := by
  obtain ⟨e,he,h⟩ := actual_origin_normalized_peripheral_row_unique M N d 1 one_ne_zero hM hN
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl | rfl
  · simp only [originKleinPole,h 0,h 1,one_mul]
  · simp only [originKleinPole,h 0,h 1,neg_sq,neg_mul,neg_neg,mul_neg,one_mul]

private theorem actual_finite_wp_model_cusp_pole (L : LambdaTriple) (S : ℝ) (j : Fin 3) :
    originKleinPole (actualFiniteWPModelCuspRow L S j) = triangleKleinCorner j := by
  let r := Real.log (S * cubicOriginHeight L j)
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hD : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (diagonal r)) Complex.I = Complex.I := by
    have he := originKleinPole_eq_actual_ideal_point (diagonal r)⁻¹
    rw [inv_inv] at he
    rw [←he]
    apply Complex.ext <;> simp [originKleinPole,diagonal_val,diagonal_inv,Real.exp_ne_zero]
  have hJ : (QuotientGroup.mk (sideFrameSL j) : PSL2) = QuotientGroup.mk (triangleCornerSL j) := by
    rw [triangleCornerSL_mk,cubicOriginFrame_eq_sideFrame]
    rfl
  rw [originKleinPole_eq_actual_ideal_point]
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((sideFrameSL j * diagonal r)⁻¹)⁻¹)
    Complex.I = _
  rw [inv_inv,slKleinAction_mul_closed _ _ hI,hD,slKleinAction_eq_of_mk_eq_closed _ _ hJ hI,
    triangleCornerSL_klein_I]

/-- The squared physical cubic lambdas are read from the fixed positive origin
words in the same explicit original cusp gauge. -/
theorem actual_finite_shape_fixed_cubic_lambda_square_readout_with_poles
    {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (v : Vertex (.inl (⟨s, x⟩ : FiniteTree)))
    (hv : ¬IsLeaf (.inl (⟨s, x⟩ : FiniteTree)) v) :
    ∃ d : Fin 3 → FreeGroup (LeafIndex s),
      (∀ j, originKleinPole (actualFiniteShapeUnitCuspAxialRow R.val
          (Fin.last (s.numLeaves + 1)) (d j) 1) =
        finiteOriginKleinTileCorner ⟨⟨s, x⟩, hx⟩ R.val (v, 1) j) ∧
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        [Fintype (Vertex (.inl ⟨s, y⟩))]
        (_T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let i := Fin.last (s.numLeaves + 1)
        let u := actualFiniteCommonShapeVertex x y v
        let w (j : Fin 3) := d j * actualFiniteShapePeripheralWord R.val i * (d j)⁻¹
        ∀ j : Fin 3,
          actualOriginUnitLambdaSquareTrace
            (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w j))
            (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w (j+1))) =
              (finiteOriginScale ⟨s, y⟩ * vertexLambdas (.inl ⟨s, y⟩) u j / Real.sqrt 2)^2 := by
  have hD (j : Fin 3) := actual_finite_shape_corner_word_readout x hx R.val.geometry.atlas v j
    (Or.inr hv)
  choose d hd using hD
  refine ⟨d,?_,?_⟩
  · intro j
    let i := Fin.last (s.numLeaves + 1)
    let L := vertexLambdas (.inl (⟨s, x⟩ : FiniteTree)) v
    let Z := bcFiniteForestLogLambdaRatios s x
    let U := finiteOriginKleinChart ⟨⟨s, x⟩, hx⟩ R.val v
    let b := d j * actualFiniteShapePeripheralWord R.val i * (d j)⁻¹
    let A := actualFiniteShapeRelativeWordSL s Z b
    let M := actualFiniteWPModelCuspRow L (finiteOriginScale ⟨s, x⟩) j * U⁻¹
    let N := actualFiniteShapeUnitCuspAxialRow R.val i (d j) 1
    obtain ⟨r,hr⟩ := hd j x hx R.val.geometry.atlas
    have hM : project M * project A * (project M)⁻¹ = project (unipotent 1) := by
      have hv' : actualFiniteCommonShapeVertex x x v = v := by
        simp [actualFiniteCommonShapeVertex]
      have h := model_corner_normalizes hx hx R R (actualFiniteCommonShapeVertex x x v) j (d j) r hr
      rwa [hv'] at h
    have hN : project N * project A * (project N)⁻¹ = project (unipotent 1) := by
      simpa only [inv_one,one_mul,mul_one] using
        actual_finite_shape_unit_cusp_axial_row_normalizes hx hx R R i (d j) 1
    have hMN := actual_origin_unit_rows_same_pole M N (project A) hM hN
    change originKleinPole N = _
    rw [←hMN]
    have hU : originKleinPole M = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U)
        (originKleinPole (actualFiniteWPModelCuspRow L (finiteOriginScale ⟨s, x⟩) j)) :=
      originKleinPole_precompose U (actualFiniteWPModelCuspRow L (finiteOriginScale ⟨s, x⟩) j)
    rw [hU,actual_finite_wp_model_cusp_pole]
    simp only [finiteOriginKleinTileCorner,Subgroup.coe_one,one_mul,U]
  · intro y hy _ T i u w j
    let Z := bcFiniteForestLogLambdaRatios s y
    let L := vertexLambdas (.inl (⟨s, y⟩ : FiniteTree)) u
    let S := finiteOriginScale (⟨s, y⟩ : FiniteTree)
    let U := finiteOriginKleinChart ⟨⟨s, y⟩, hy⟩ T.val u
    let M (j : Fin 3) := actualFiniteWPModelCuspRow L S j * U⁻¹
    let N (j : Fin 3) := actualFiniteShapeUnitCuspAxialRow T.val i (d j) 1
    let B (j : Fin 3) := actualFiniteShapeRelativeWordSL s Z (w j)
    have hM (k : Fin 3) :
        project (M k) * project (B k) * (project (M k))⁻¹ = project (unipotent 1) := by
      obtain ⟨r,hr⟩ := hd k y hy T.val.geometry.atlas
      exact model_corner_normalizes hx hy R T u k (d k) r hr
    have hN (k : Fin 3) :
        project (N k) * project (B k) * (project (N k))⁻¹ = project (unipotent 1) := by
      simpa only [inv_one,one_mul,mul_one] using
        actual_finite_shape_unit_cusp_axial_row_normalizes hx hy R T i (d k) 1
    have hLambda := actual_origin_lambda_equal_of_normalized_peripheral_rows
      (N j) (N (j+1)) (M j) (M (j+1)) (project (B j)) (project (B (j+1))) 1 1
      one_ne_zero one_ne_zero (hN j) (hM j) (hN (j+1)) (hM (j+1))
    change actualOriginUnitLambdaSquareTrace (B j) (B (j+1)) = (S * L j / Real.sqrt 2)^2
    rw [←actual_origin_unit_lambda_square_eq_trace (N j) (N (j+1)) (B j) (B (j+1))
      (hN j) (hN (j+1)),hLambda]
    change (actualOriginPhysicalLambda (actualFiniteWPModelCuspRow L S j * U⁻¹)
      (actualFiniteWPModelCuspRow L S (j+1) * U⁻¹))^2 = _
    rw [actual_origin_physical_lambda_right_frame,actual_finite_wp_model_cubic_lambda L S
      (actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩)
      (vertexLambdas_positive (.inl (⟨s, y⟩ : FiniteTree)) hy u) j]


/-- The squared physical cubic lambdas are read from the fixed positive origin
words in the same explicit original cusp gauge. -/
theorem actual_finite_shape_fixed_cubic_lambda_square_readout {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (v : Vertex (.inl (⟨s, x⟩ : FiniteTree)))
    (hv : ¬IsLeaf (.inl (⟨s, x⟩ : FiniteTree)) v) :
    ∃ d : Fin 3 → FreeGroup (LeafIndex s),
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        [Fintype (Vertex (.inl ⟨s, y⟩))]
        (_T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let i := Fin.last (s.numLeaves + 1)
        let u := actualFiniteCommonShapeVertex x y v
        let w (j : Fin 3) := d j * actualFiniteShapePeripheralWord R.val i * (d j)⁻¹
        ∀ j : Fin 3,
          actualOriginUnitLambdaSquareTrace
            (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w j))
            (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w (j+1))) =
              (finiteOriginScale ⟨s, y⟩ * vertexLambdas (.inl ⟨s, y⟩) u j / Real.sqrt 2)^2 := by
  obtain ⟨d,_,hd⟩ := actual_finite_shape_fixed_cubic_lambda_square_readout_with_poles hx R v hv
  exact ⟨d,hd⟩

/-- The three original cubic log-lambdas are read from fixed positive origin
words, with the same explicit gauge on all three sides at every strict parameter. -/
theorem actual_finite_shape_fixed_cubic_log_lambda_readout {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (v : Vertex (.inl (⟨s, x⟩ : FiniteTree)))
    (hv : ¬IsLeaf (.inl (⟨s, x⟩ : FiniteTree)) v) :
    ∃ d : Fin 3 → FreeGroup (LeafIndex s),
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        [Fintype (Vertex (.inl ⟨s, y⟩))]
        (_T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let i := Fin.last (s.numLeaves + 1)
        let u := actualFiniteCommonShapeVertex x y v
        let w (j : Fin 3) := d j * actualFiniteShapePeripheralWord R.val i * (d j)⁻¹
        ∀ j : Fin 3,
          actualFiniteShapeUnitLogLambda s (bcFiniteForestLogLambdaRatios s y) (w j) (w (j+1)) =
            Real.log (finiteOriginScale ⟨s, y⟩ *
              vertexLambdas (.inl ⟨s, y⟩) u j / Real.sqrt 2) := by
  obtain ⟨d,hd⟩ := actual_finite_shape_fixed_cubic_lambda_square_readout hx R v hv
  refine ⟨d,?_⟩
  intro y hy _ T i u w j
  have h := hd y hy T j
  change actualOriginUnitLambdaSquareTrace
    (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w j))
    (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w (j+1))) = _ at h
  unfold actualFiniteShapeUnitLogLambda
  rw [h,Real.sqrt_sq]
  exact (div_pos (mul_pos (actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩)
    (vertexLambdas_positive (.inl (⟨s, y⟩ : FiniteTree)) hy u j)) (by positivity)).le

/-- The two actual intrinsic log ratios of every named cubic angle are
differences of fixed original peripheral-word traces. The unit cusp gauge cancels exactly. -/
theorem actual_finite_shape_cubic_ratios_from_positive_fixed_words {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (c : CubicIndex s) :
    ∃ d : Fin 3 → FreeGroup (LeafIndex s),
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        [Fintype (Vertex (.inl ⟨s, y⟩))]
        (_T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let i := Fin.last (s.numLeaves + 1)
        let w (j : Fin 3) := d j * actualFiniteShapePeripheralWord R.val i * (d j)⁻¹
        let l (j : Fin 3) := actualFiniteShapeUnitLogLambda s (bcFiniteForestLogLambdaRatios s y)
          (w j) (w (j+1))
        bcAngleLogLambdaRatios (cubicAngles s y c) = (l 1 - l 0, l 2 - l 0) ∧
          ∀ j : Fin 3, 0 < actualOriginUnitLambdaSquareTrace
            (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w j))
            (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s y) (w (j+1))) := by
  let v := actualCubicVertex (⟨s, x⟩ : FiniteTree) c
  have hv : ¬IsLeaf (.inl (⟨s, x⟩ : FiniteTree)) v := by
    change vertexAngles _ v ≠ none
    rw [show vertexAngles (.inl ⟨s, x⟩) v = some (cubicAngles s x c) from
      actual_vertexAngles_cubic ⟨s, x⟩ c]
    exact Option.some_ne_none _
  obtain ⟨d,hd⟩ := actual_finite_shape_fixed_cubic_lambda_square_readout hx R v hv
  refine ⟨d,?_⟩
  intro y hy _ T i w l
  let u := actualCubicVertex (⟨s, y⟩ : FiniteTree) c
  have hU : actualFiniteCommonShapeVertex x y v = u := by
    dsimp only [v,u,actualFiniteCommonShapeVertex,actualCubicVertex]
    rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  have hValue (j : Fin 3) : 0 < finiteOriginScale ⟨s, y⟩ *
        vertexLambdas (.inl ⟨s, y⟩) u j / Real.sqrt 2 :=
    div_pos (mul_pos (actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩)
      (vertexLambdas_positive (.inl (⟨s, y⟩ : FiniteTree)) hy u j)) (by positivity)
  have hSquare (j : Fin 3) := hd y hy T j
  refine ⟨?_,fun j => by rw [hSquare j,hU]; exact sq_pos_of_pos (hValue j)⟩
  have hLog (j : Fin 3) :
      l j = Real.log (finiteOriginScale ⟨s, y⟩ *
        vertexLambdas (.inl ⟨s, y⟩) u j / Real.sqrt 2) := by
    dsimp only [l,actualFiniteShapeUnitLogLambda]
    rw [hSquare j,hU,Real.sqrt_sq (hValue j).le]
  have hUV : vertexAngles (.inl ⟨s, y⟩) u = some (cubicAngles s y c) :=
    actual_vertexAngles_cubic ⟨s, y⟩ c
  have hP : cubicAngles s y c ∈ actualBCTwoLeafOpenCell :=
    strict_cubicAngles_positive s 0 y hy c
  rw [actual_bc_vertex_log_lambda_ratios _ u _ hUV hP,hLog 1,hLog 2,hLog 0]
  have hG : 0 < finiteOriginScale ⟨s, y⟩ / Real.sqrt 2 :=
    div_pos (actual_finiteOriginScale_positive ⟨⟨s, y⟩, hy⟩) (by positivity)
  have hRead (j : Fin 3) :
      Real.log (finiteOriginScale ⟨s, y⟩ * vertexLambdas (.inl ⟨s, y⟩) u j / Real.sqrt 2) =
        Real.log (finiteOriginScale ⟨s, y⟩ / Real.sqrt 2) +
          Real.log (vertexLambdas (.inl ⟨s, y⟩) u j) := by
    rw [mul_div_right_comm, Real.log_mul hG.ne'
      (vertexLambdas_positive (.inl (⟨s, y⟩ : FiniteTree)) hy u j).ne']
  rw [hRead 0,hRead 1,hRead 2]
  apply Prod.ext <;> dsimp only <;> ring

/-- The two actual intrinsic log ratios of every named cubic angle are
differences of fixed original peripheral-word traces. The unit cusp gauge cancels exactly. -/
theorem actual_finite_shape_cubic_ratios_from_fixed_words {s : Shape} {x : Coordinates s}
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (c : CubicIndex s) :
    ∃ d : Fin 3 → FreeGroup (LeafIndex s),
      ∀ (y : Coordinates s) (hy : StrictAdmissible 0 s y)
        [Fintype (Vertex (.inl ⟨s, y⟩))]
        (_T : ActualFiniteNormalizedRealization ⟨⟨s, y⟩, hy⟩),
        let i := Fin.last (s.numLeaves + 1)
        let w (j : Fin 3) := d j * actualFiniteShapePeripheralWord R.val i * (d j)⁻¹
        let l (j : Fin 3) := actualFiniteShapeUnitLogLambda s (bcFiniteForestLogLambdaRatios s y)
          (w j) (w (j+1))
        bcAngleLogLambdaRatios (cubicAngles s y c) = (l 1 - l 0, l 2 - l 0) := by
  obtain ⟨d,hd⟩ := actual_finite_shape_cubic_ratios_from_positive_fixed_words hx R c
  exact ⟨d,fun y hy _ T => (hd y hy T).1⟩

end WP.V5.Brownian.BC.FiniteForestGeometry
