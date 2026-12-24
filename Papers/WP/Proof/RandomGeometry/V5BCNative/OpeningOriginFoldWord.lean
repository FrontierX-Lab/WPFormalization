import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningPositiveFoldGroup
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses

/-! The finite developed tree supplies the actual indicated origin
side cycle. Its letters are the actual terminal folds, and the
target occurs exactly once, with its prescribed sign. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

open scoped MatrixGroups Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.SideDevelopment WP.V5.Brownian.BC.Common WP.V5.CuspOpening

private def cornerColumn (j : Fin 3) : Fin 2 → ℝ :=
  if j = 0 then ![0,1] else if j = 1 then ![1,1] else ![1,0]

private def sendsCorner (A : SL(2,ℝ)) (i j : Fin 3) : Prop :=
  ∃ s : ℝ, s ≠ 0 ∧ A.val.mulVec (cornerColumn i) = s • cornerColumn j

private theorem corner_mul {A B : SL(2,ℝ)} {i j k : Fin 3}
    (hA : sendsCorner A j k) (hB : sendsCorner B i j) : sendsCorner (A*B) i k := by
  obtain ⟨a,ha,hA⟩ := hA
  obtain ⟨b,hb,hB⟩ := hB
  refine ⟨b*a,mul_ne_zero hb ha,?_⟩
  change (A.val*B.val).mulVec (cornerColumn i) = _
  rw [←Matrix.mulVec_mulVec,hB,Matrix.mulVec_smul,hA,smul_smul]

private theorem corner_inv {A : SL(2,ℝ)} {i j : Fin 3}
    (h : sendsCorner A i j) : sendsCorner A⁻¹ j i := by
  obtain ⟨a,ha,h⟩ := h
  have hId : A⁻¹.val * A.val = 1 := by
    change (A⁻¹ * A).val = _
    rw [inv_mul_cancel]
    rfl
  have he : cornerColumn i = a • A⁻¹.val.mulVec (cornerColumn j) := by
    have H := congrArg (fun v : Fin 2 → ℝ => A⁻¹.val.mulVec v) h
    simpa only [Matrix.mulVec_mulVec,hId,Matrix.one_mulVec,Matrix.mulVec_smul] using H
  refine ⟨a⁻¹,inv_ne_zero ha,?_⟩
  rw [he,smul_smul,inv_mul_cancel₀ ha,one_smul]

private theorem side_frame_corner_zero (j : Fin 3) : sendsCorner (sideFrameSL j) 0 (j+1) := by
  fin_cases j
  · refine ⟨1,one_ne_zero,?_⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨1,one_ne_zero,?_⟩
    change (1:Matrix (Fin 2) (Fin 2) ℝ).mulVec (cornerColumn 0) = 1 • cornerColumn 0
    rw [Matrix.one_mulVec,one_smul]

private theorem side_frame_corner_top (j : Fin 3) : sendsCorner (sideFrameSL j) 2 j := by
  fin_cases j
  · refine ⟨-1,neg_ne_zero.mpr one_ne_zero,?_⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨1,one_ne_zero,?_⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨1,one_ne_zero,?_⟩
    change (1:Matrix (Fin 2) (Fin 2) ℝ).mulVec (cornerColumn 2) = 1 • cornerColumn 2
    rw [Matrix.one_mulVec,one_smul]

private theorem reversal_corner_zero (m : ℝ) : sendsCorner (reversalSL m) 0 2 := by
  refine ⟨-Real.exp (-m/2),neg_ne_zero.mpr (Real.exp_pos _).ne',?_⟩
  ext i
  fin_cases i <;> norm_num [reversalSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem reversal_corner_top (m : ℝ) : sendsCorner (reversalSL m) 2 0 := by
  refine ⟨Real.exp (m/2),(Real.exp_pos _).ne',?_⟩
  ext i
  fin_cases i <;> norm_num [reversalSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private def sideStepSL (j : Fin 3) (m : ℝ) : SL(2,ℝ) :=
  sideFrameSL j * (reversalSL m)⁻¹ * (sideFrameSL 0)⁻¹

private theorem sideStepSL_projects (j : Fin 3) (m : ℝ) :
    (QuotientGroup.mk (sideStepSL j m):PSL2) = developingStep j 0 m := by
  simp only [sideStepSL,developingStep,seamMap,sideFrame,reversal,
    QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  group

private theorem sideStep_zero (j : Fin 3) (m : ℝ) : sendsCorner (sideStepSL j m) 0 (j+1) :=
  corner_mul (corner_mul (side_frame_corner_zero j) (corner_inv (reversal_corner_zero m)))
    (corner_inv (side_frame_corner_top 0))

private theorem sideStep_one (j : Fin 3) (m : ℝ) : sendsCorner (sideStepSL j m) 1 j :=
  corner_mul (corner_mul (side_frame_corner_top j) (corner_inv (reversal_corner_top m)))
    (corner_inv (side_frame_corner_zero 0))

private theorem conjugate_corner {S A : SL(2,ℝ)} {i j k l : Fin 3}
    (hS : sendsCorner S i j) (hA : sendsCorner A i k) (hA' : sendsCorner A j l) :
    sendsCorner (A*S*A⁻¹) k l := corner_mul (corner_mul hA' hS) (corner_inv hA)

private theorem translation_corner : sendsCorner leafTranslationSL 0 1 := by
  refine ⟨1,one_ne_zero,?_⟩
  ext i
  fin_cases i <;> norm_num [leafTranslationSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- Total exponent of the actual target letter, with the sign of the
original normalized fold. -/
def openingTargetExponent (t : FiniteTree) :
    FreeGroup (OpeningFoldIndex t) →* Multiplicative ℤ :=
  FreeGroup.lift (fun v => Multiplicative.ofAdd (if v.val = rootVertex _ then 1 else 0))

/-- The square of the scale of an actual ideal corner column is recorded
as an exponential, so the arbitrary sign of the SL lift drops out. -/
private def sendsCornerAtScale (A : SL(2, ℝ)) (i j : Fin 3) (s : ℝ) : Prop :=
  ∃ a : ℝ, A.val.mulVec (cornerColumn i) = a • cornerColumn j ∧ a^2 = Real.exp s

private theorem sends_corner_at_scale_mul {A B : SL(2, ℝ)} {i j k : Fin 3} {s t : ℝ}
    (hA : sendsCornerAtScale A j k s) (hB : sendsCornerAtScale B i j t) :
    sendsCornerAtScale (A * B) i k (s + t) := by
  obtain ⟨a,ha,ha'⟩ := hA
  obtain ⟨b,hb,hb'⟩ := hB
  refine ⟨b*a,?_,?_⟩
  · change (A.val * B.val).mulVec (cornerColumn i) = _
    rw [←Matrix.mulVec_mulVec,hb,Matrix.mulVec_smul,ha,smul_smul]
  · rw [mul_pow,ha',hb',Real.exp_add,mul_comm]

private theorem sends_corner_at_scale_inv {A : SL(2, ℝ)} {i j : Fin 3} {s : ℝ}
    (h : sendsCornerAtScale A i j s) : sendsCornerAtScale A⁻¹ j i (-s) := by
  obtain ⟨a,ha,ha'⟩ := h
  have hn : a ≠ 0 := by
    rintro rfl
    have hn := Real.exp_pos s
    norm_num at ha'
    linarith
  have hId : A⁻¹.val * A.val = 1 := by
    change (A⁻¹ * A).val = _
    rw [inv_mul_cancel]
    rfl
  have he : cornerColumn i = a • A⁻¹.val.mulVec (cornerColumn j) := by
    have H := congrArg (fun v : Fin 2 → ℝ => A⁻¹.val.mulVec v) ha
    simpa only [Matrix.mulVec_mulVec,hId,Matrix.one_mulVec,Matrix.mulVec_smul] using H
  refine ⟨a⁻¹,?_,?_⟩
  · rw [he,smul_smul,inv_mul_cancel₀ hn,one_smul]
  · rw [inv_pow,ha',Real.exp_neg]

private theorem side_frame_zero_at_scale (j : Fin 3) :
    sendsCornerAtScale (sideFrameSL j) 0 (j+1) 0 := by
  fin_cases j
  · refine ⟨1,?_,by norm_num⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨-1,?_,by norm_num⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨1,?_,by norm_num⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (cornerColumn 0) = 1 • cornerColumn 0
    rw [Matrix.one_mulVec,one_smul]

private theorem side_frame_top_at_scale (j : Fin 3) :
    sendsCornerAtScale (sideFrameSL j) 2 j 0 := by
  fin_cases j
  · refine ⟨-1,?_,by norm_num⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨1,?_,by norm_num⟩
    ext i
    fin_cases i <;> norm_num [sideFrameSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · refine ⟨1,?_,by norm_num⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec (cornerColumn 2) = 1 • cornerColumn 2
    rw [Matrix.one_mulVec,one_smul]

private theorem reversal_zero_at_scale (m : ℝ) :
    sendsCornerAtScale (reversalSL m) 0 2 (-m) := by
  refine ⟨-Real.exp (-m/2),?_,?_⟩
  · ext i
    fin_cases i <;> norm_num [reversalSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rw [neg_sq,pow_two,←Real.exp_add]
    congr 1
    ring

private theorem reversal_top_at_scale (m : ℝ) :
    sendsCornerAtScale (reversalSL m) 2 0 m := by
  refine ⟨Real.exp (m/2),?_,?_⟩
  · ext i
    fin_cases i <;> norm_num [reversalSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · rw [pow_two,←Real.exp_add]
    congr 1
    ring

private theorem side_step_zero_at_scale (j : Fin 3) (m : ℝ) :
    sendsCornerAtScale (sideStepSL j m) 0 (j+1) m := by
  have h := sends_corner_at_scale_mul
    (sends_corner_at_scale_mul (side_frame_zero_at_scale j)
      (sends_corner_at_scale_inv (reversal_zero_at_scale m)))
    (sends_corner_at_scale_inv (side_frame_top_at_scale 0))
  simpa [sideStepSL] using h

private theorem side_step_one_at_scale (j : Fin 3) (m : ℝ) :
    sendsCornerAtScale (sideStepSL j m) 1 j (-m) := by
  have h := sends_corner_at_scale_mul
    (sends_corner_at_scale_mul (side_frame_top_at_scale j)
      (sends_corner_at_scale_inv (reversal_top_at_scale m)))
    (sends_corner_at_scale_inv (side_frame_zero_at_scale 0))
  simpa [sideStepSL] using h

private theorem translation_at_scale : sendsCornerAtScale leafTranslationSL 0 1 0 := by
  refine ⟨1,?_,by norm_num⟩
  ext i
  fin_cases i <;> norm_num [leafTranslationSL,cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem vertex_centre_sum_zero (c : Code) (v : Vertex c) :
    vertexCentre c v 0 + vertexCentre c v 1 + vertexCentre c v 2 = 0 := by
  cases h : vertexAngles c v with
  | none => simp [vertexCentre,h]
  | some ab =>
    simp only [vertexCentre,h]
    unfold sideCentre
    rw [ite_eq_left rfl,ite_eq_right (by decide : (1 : Fin 3) ≠ 0),
      ite_eq_left rfl,ite_eq_right (by decide : (2 : Fin 3) ≠ 0),
      ite_eq_right (by decide : (2 : Fin 3) ≠ 1)]
    ring

private theorem binaryTree_numLeaves_map {α β : Type} (f : α → β) (T : BinaryTree α) :
    (T.map f).numLeaves = T.numLeaves := by
  induction T with
  | nil => rfl
  | node a l r hl hr => simp only [BinaryTree.map,BinaryTree.numLeaves,hl,hr]

/-- The total exponent of the oriented terminal folds. -/
def openingOriginTotalExponent (t : FiniteTree) :
    FreeGroup (OpeningFoldIndex t) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd 1)

private theorem develop_child_local_word {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (v u : Vertex (.inl t)) (j : Fin 3) (hSide : AdjacentSides (.inl t) v j u 0)
    (w : FreeGroup (OpeningFoldIndex t)) (S : SL(2,ℝ))
    (hS : (QuotientGroup.mk S:PSL2) = (D.chart u)⁻¹ * openingFoldHom D 0 w * D.chart u) :
    let M := sideStepSL j (vertexCentre (.inl t) v j+vertexCentre (.inl t) u 0)
    (QuotientGroup.mk (M*S*M⁻¹):PSL2) = (D.chart v)⁻¹ * openingFoldHom D 0 w * D.chart v := by
  intro M
  let m := vertexCentre (.inl t) v j+vertexCentre (.inl t) u 0
  have hM : (QuotientGroup.mk M:PSL2) = developingStep j 0 m := sideStepSL_projects j m
  have hu := chart_step D v u j 0 hSide
  rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,hM,hS,hu]
  change developingStep j 0 m * ((D.chart v * developingStep j 0 m)⁻¹ *
    openingFoldHom D 0 w * (D.chart v * developingStep j 0 m)) * (developingStep j 0 m)⁻¹ = _
  group

private theorem developed_subtree_connects_root_corners (t : FiniteTree) (D : DevelopingAtlas (.inl t))
    (T : AngleTree) (p : List Bool) (a : ℝ) (hp : ValidAddress (.inl t) p)
    (hTrace : trace (.inl t) p = some (.finite T,a)) :
    let v := addressVertex (.inl t) p hp
    ∃ (w : FreeGroup (OpeningFoldIndex t)) (S : SL(2,ℝ)),
      openingTargetExponent t w = 1 ∧
      (∀ d : ℝ, openingFoldHom D d w = openingFoldHom D 0 w) ∧
      (QuotientGroup.mk S:PSL2) = (D.chart v)⁻¹ * openingFoldHom D 0 w * D.chart v ∧
      sendsCorner S 0 1 ∧ sendsCornerAtScale S 0 1 (2 * vertexCentre (.inl t) v 0) ∧
      Multiplicative.toAdd (openingOriginTotalExponent t w) = (T.numLeaves : ℤ) := by
  induction T generalizing p a with
  | nil =>
    intro v
    have hv : IsLeaf (.inl t) v := by
      simp [v,IsLeaf,vertexAngles,addressVertex,hTrace,nodeAngles]
    let u : OpeningFoldIndex t := ⟨v,hv⟩
    have hroot : u.val ≠ rootVertex _ := by
      intro h
      exact Option.some_ne_none _ (congrArg Subtype.val h)
    refine ⟨FreeGroup.of u,leafTranslationSL,?_,?_,?_,translation_corner,?_,?_⟩
    · simp [openingTargetExponent,hroot]
    · intro d
      simp [openingFoldHom,openingFoldGenerator,hroot]
    · simp only [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,ite_eq_right hroot]
      change leafTranslation = (D.chart v)⁻¹ * foldGenerator D v * D.chart v
      unfold foldGenerator
      group
    · change vertexAngles (.inl t) v = none at hv
      simpa only [vertexCentre,hv,mul_zero] using translation_at_scale
    · simp [openingOriginTotalExponent,BinaryTree.numLeaves]
  | node ab l r ihL ihR =>
    intro v
    have hL : trace (.inl t) (p++[false]) =
        some (.finite l,a+leftLabelIncrement ab.1 ab.2) := by
      simp [FirstCut.trace_append_one,hTrace,nextState]
    have hR : trace (.inl t) (p++[true]) =
        some (.finite r,a+rightLabelIncrement ab.1 ab.2) := by
      simp [FirstCut.trace_append_one,hTrace,nextState]
    have hpL : ValidAddress (.inl t) (p++[false]) := by simp [ValidAddress,hL]
    have hpR : ValidAddress (.inl t) (p++[true]) := by simp [ValidAddress,hR]
    let vL := addressVertex (.inl t) (p++[false]) hpL
    let vR := addressVertex (.inl t) (p++[true]) hpR
    have heL : AdjacentSides (.inl t) v 1 vL 0 :=
      ⟨rfl,p++[false],rfl,Or.inr ⟨p,false,rfl,rfl,rfl⟩⟩
    have heR : AdjacentSides (.inl t) v 2 vR 0 :=
      ⟨rfl,p++[true],rfl,Or.inr ⟨p,true,rfl,rfl,rfl⟩⟩
    obtain ⟨wL,sL,hEL,hWL,hSL,hCL,hScaleL,hCountL⟩ := ihL (p++[false]) _ hpL hL
    obtain ⟨wR,sR,hER,hWR,hSR,hCR,hScaleR,hCountR⟩ := ihR (p++[true]) _ hpR hR
    let mL := vertexCentre (.inl t) v 1+vertexCentre (.inl t) vL 0
    let mR := vertexCentre (.inl t) v 2+vertexCentre (.inl t) vR 0
    let ML := sideStepSL 1 mL
    let MR := sideStepSL 2 mR
    let A := ML*sL*ML⁻¹
    let B := MR*sR*MR⁻¹
    have hA := develop_child_local_word D v vL 1 heL wL sL hSL
    have hB := develop_child_local_word D v vR 2 heR wR sR hSR
    have hAL : sendsCorner A 2 1 :=
      conjugate_corner hCL (sideStep_zero 1 mL) (sideStep_one 1 mL)
    have hBR : sendsCorner B 0 2 :=
      conjugate_corner hCR (sideStep_zero 2 mR) (sideStep_one 2 mR)
    refine ⟨wL*wR,A*B,by rw [map_mul,hEL,hER,mul_one],?_,?_,corner_mul hAL hBR,?_,?_⟩
    · intro d
      rw [map_mul,map_mul,hWL,hWR]
    · rw [QuotientGroup.mk_mul,hA,hB,map_mul]
      group
    · have hl := sends_corner_at_scale_mul
        (sends_corner_at_scale_mul (side_step_one_at_scale 1 mL) hScaleL)
        (sends_corner_at_scale_inv (side_step_zero_at_scale 1 mL))
      have hr := sends_corner_at_scale_mul
        (sends_corner_at_scale_mul (side_step_one_at_scale 2 mR) hScaleR)
        (sends_corner_at_scale_inv (side_step_zero_at_scale 2 mR))
      have he := sends_corner_at_scale_mul hl hr
      have hs := vertex_centre_sum_zero (.inl t) v
      have hExp : -mL + 2 * vertexCentre (.inl t) vL 0 + -mL +
          (-mR + 2 * vertexCentre (.inl t) vR 0 + -mR) = 2 * vertexCentre (.inl t) v 0 := by
        dsimp only [mL,mR]
        linarith only [hs]
      rw [hExp] at he
      exact he
    · rw [map_mul,toAdd_mul,hCountL,hCountR]
      exact (Int.natCast_add l.numLeaves r.numLeaves).symm

/-- The actual subword of all the other terminal folds carries the
right ideal origin representative to the left one. In the opened
group its matrices are exactly the old ones. -/
private theorem actual_non_target_origin_return_word_with_scale (t : FiniteTree)
    (D : DevelopingAtlas (.inl t)) :
    ∃ (w : FreeGroup (OpeningFoldIndex t)) (Q : SL(2,ℝ)),
      openingTargetExponent t w = 1 ∧
      (∀ d : ℝ, openingFoldHom D d w = (QuotientGroup.mk Q:PSL2)) ∧
      Q 0 0+Q 0 1 = 0 ∧ sendsCornerAtScale Q 1 0 0 ∧
      Multiplicative.toAdd (openingOriginTotalExponent t w) = (t.1.numLeaves : ℤ) := by
  let T := decode t.1 t.2
  have hTrace : trace (.inl t) [] = some (.finite T,0) := by rfl
  have hp : ValidAddress (.inl t) [] := by simp [ValidAddress,hTrace]
  let v := addressVertex (.inl t) [] hp
  let r := rootVertex (.inl t)
  have hSide : AdjacentSides (.inl t) r 0 v 0 := ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨w,S,hE,hW,hS,hC,hScale,hCount⟩ := developed_subtree_connects_root_corners t D T [] 0 hp hTrace
  let m := vertexCentre (.inl t) r 0+vertexCentre (.inl t) v 0
  let M := sideStepSL 0 m
  let Q := M*S*M⁻¹
  have hQ : (QuotientGroup.mk Q:PSL2) = openingFoldHom D 0 w := by
    have h := develop_child_local_word D r v 0 hSide w S hS
    change (QuotientGroup.mk Q:PSL2) = (D.chart r)⁻¹ * openingFoldHom D 0 w * D.chart r at h
    simpa only [r,D.root_chart,inv_one,one_mul,mul_one] using h
  have hCorner : sendsCorner Q 1 0 :=
    conjugate_corner hC (sideStep_zero 0 m) (sideStep_one 0 m)
  obtain ⟨q,_,hq⟩ := hCorner
  refine ⟨w,Q,hE,fun d => (hW d).trans hQ.symm,?_,?_,?_⟩
  · have h := congrFun hq 0
    simpa [cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] using h
  · have he := sends_corner_at_scale_mul
      (sends_corner_at_scale_mul (side_step_one_at_scale 0 m) hScale)
      (sends_corner_at_scale_inv (side_step_zero_at_scale 0 m))
    have hRoot : vertexCentre (.inl t) r 0 = 0 := rfl
    have hExp : -m + 2 * vertexCentre (.inl t) v 0 + -m = 0 := by
      dsimp only [m]
      rw [hRoot]
      ring
    rw [hExp] at he
    exact he
  · have hNum := congrArg BinaryTree.numLeaves (VertexRoot.eraseAngles_decode t.1 t.2)
    have hSize : T.numLeaves = t.1.numLeaves := by
      rw [←hNum]
      simp [T,VertexRoot.eraseAngles,binaryTree_numLeaves_map]
    rw [hCount,hSize]

/-- The actual subword of all other terminal folds, in the unchanged
original frame. -/
theorem actual_non_target_origin_return_word (t : FiniteTree) (D : DevelopingAtlas (.inl t)) :
    ∃ (w : FreeGroup (OpeningFoldIndex t)) (Q : SL(2,ℝ)),
      openingTargetExponent t w = 1 ∧
      (∀ d : ℝ, openingFoldHom D d w = (QuotientGroup.mk Q:PSL2)) ∧
      Q 0 0+Q 0 1 = 0 := by
  obtain ⟨w,Q,hE,hW,hQ,_,_⟩ := actual_non_target_origin_return_word_with_scale t D
  exact ⟨w,Q,hE,hW,hQ⟩

/-- The actual complete origin side word fixes the same ideal point
for every target strength. Its trace is unchanged by the replacement
of the sole target factor. -/
theorem actual_origin_side_cycle_trace_fixed (t : FiniteTree) (D : DevelopingAtlas (.inl t)) :
    ∃ (w : FreeGroup (OpeningFoldIndex t)) (Q : SL(2,ℝ)),
      Multiplicative.toAdd (openingTargetExponent t w) = 1 ∧
      (∀ d : ℝ, openingFoldHom D d w = (QuotientGroup.mk (Q*openingMatrix d):PSL2)) ∧
      (∀ d : ℝ, (Q*openingMatrix d) 0 1 = 0) ∧
      (∀ d : ℝ, Matrix.trace (Q*openingMatrix d).val = Matrix.trace (Q*openingMatrix 0).val) := by
  obtain ⟨w,Q,hE,hW,hQ⟩ := actual_non_target_origin_return_word t D
  let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
  refine ⟨w*FreeGroup.of v,Q,?_,?_,?_,?_⟩
  · rw [map_mul,hE,one_mul]
    simp [openingTargetExponent,v]
  · intro d
    rw [map_mul,hW d]
    simp [openingFoldHom,openingFoldGenerator,v,QuotientGroup.mk_mul]
  · intro d
    change (Q.val * !![1+d,1;d,1]) 0 1 = 0
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using hQ
  · intro d
    change Matrix.trace (Q.val * !![1+d,1;d,1]) = Matrix.trace (Q.val * !![1+(0:ℝ),1;0,1])
    simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_one,add_zero,mul_zero]
    linear_combination d*hQ


/-- Before any finite cusp atlas is chosen, the actual complete side cycle
is a nontrivial primitive parabolic candidate at the original ideal zero.
Its total exponent distinguishes it from every single leaf fold. -/
theorem actual_origin_side_cycle_at_zero (t : FiniteTree) (D : DevelopingAtlas (.inl t)) :
    ∃ (w : FreeGroup (OpeningFoldIndex t)) (A : SL(2, ℝ)),
      Multiplicative.toAdd (openingTargetExponent t w) = 1 ∧
      Multiplicative.toAdd (openingOriginTotalExponent t w) = (t.1.numLeaves : ℤ) + 1 ∧
      openingFoldHom D 0 w = (QuotientGroup.mk A : PSL2) ∧
      A 0 1 = 0 ∧ |Matrix.trace A.val| = 2 ∧ (QuotientGroup.mk A : PSL2) ≠ 1 := by
  obtain ⟨w,Q,hE,hW,_,hScale,hCount⟩ := actual_non_target_origin_return_word_with_scale t D
  let v : OpeningFoldIndex t := ⟨rootVertex _,rfl⟩
  let A := Q * leafTranslationSL
  have hEval : openingFoldHom D 0 (w * FreeGroup.of v) = (QuotientGroup.mk A : PSL2) := by
    rw [map_mul,hW 0,openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]
    simp [A,v,foldGenerator,D.root_chart,leafTranslation,QuotientGroup.mk_mul]
  have hFull : Multiplicative.toAdd (openingTargetExponent t (w * FreeGroup.of v)) = 1 := by
    rw [map_mul,hE,one_mul]
    simp [openingTargetExponent,v]
  obtain ⟨q,hq,hq2⟩ := sends_corner_at_scale_mul hScale translation_at_scale
  change A.val.mulVec (cornerColumn 0) = q • cornerColumn 0 at hq
  have ha01 : A 0 1 = 0 := by
    simpa [cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun hq 0
  have ha11 : A 1 1 = q := by
    simpa [cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun hq 1
  have hSq : q^2 = 1 := by simpa using hq2
  have hDet : A 0 0 * q = 1 := by
    have h := A.det_coe
    rw [Matrix.det_fin_two] at h
    change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at h
    simpa only [ha01,ha11,zero_mul,sub_zero] using h
  obtain hq₁ | hq₁ := sq_eq_one_iff.mp hSq
  all_goals
    have hTr : |Matrix.trace A.val| = 2 := by
      simp only [Matrix.trace_fin_two]
      change |A 0 0 + A 1 1| = 2
      rw [ha11,hq₁]
      rw [hq₁] at hDet
      have ha00 : A 0 0 = q := by rw [hq₁]; linarith only [hDet]
      norm_num [ha00,hq₁]
    refine ⟨w * FreeGroup.of v,A,hFull,?_,hEval,ha01,hTr,?_⟩
    · rw [map_mul,show openingOriginTotalExponent t (FreeGroup.of v) =
        Multiplicative.ofAdd 1 by simp [openingOriginTotalExponent]]
      rw [toAdd_mul,toAdd_ofAdd,hCount]
    · intro h
      have h' : openingFoldHom D 0 (w * FreeGroup.of v) = openingFoldHom D 0 1 := by
        rw [hEval,h,map_one]
      have hOne := openingFoldHom_injective D (le_rfl : (0 : ℝ) ≤ 0) h'
      rw [hOne,map_one] at hFull
      exact (zero_ne_one : (0 : ℤ) ≠ 1) hFull


/-- The origin corner can be reached by one actual unchanged word
from the distinguished left ideal point. The frame is the literal
SL representative of its development. -/
private def openingOriginCornerReachable {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (B : SL(2,ℝ)) (i : Fin 3) : Prop :=
  ∃ (w : FreeGroup (OpeningFoldIndex t)) (A : SL(2,ℝ)),
    (∀ d : ℝ, (QuotientGroup.mk A:PSL2) = openingFoldHom D d w) ∧ sendsCorner (B⁻¹*A) 0 i

private theorem opening_origin_corner_advance_zero {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (B : SL(2,ℝ)) (j : Fin 3) (m : ℝ)
    (h : openingOriginCornerReachable D B (j+1)) :
    openingOriginCornerReachable D (B*sideStepSL j m) 0 := by
  obtain ⟨w,A,hW,hA⟩ := h
  refine ⟨w,A,hW,?_⟩
  have hC := corner_mul (corner_inv (sideStep_zero j m)) hA
  convert hC using 1
  group

private theorem opening_origin_corner_advance_one {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (B : SL(2,ℝ)) (j : Fin 3) (m : ℝ)
    (h : openingOriginCornerReachable D B j) :
    openingOriginCornerReachable D (B*sideStepSL j m) 1 := by
  obtain ⟨w,A,hW,hA⟩ := h
  refine ⟨w,A,hW,?_⟩
  have hC := corner_mul (corner_inv (sideStep_one j m)) hA
  convert hC using 1
  group

private theorem finite_opening_address_trace (t : FiniteTree) (p : List Bool)
    (hp : ValidAddress (.inl t) p) : ∃ T a, trace (.inl t) p = some (.finite T,a) := by
  cases hTrace : trace (.inl t) p with
  | none => simp [ValidAddress,hTrace] at hp
  | some u =>
    obtain ⟨T,hT⟩ := WP.V5.Brownian.BC.VertexRoot.trace_finite t p u hTrace
    exact ⟨T,u.2,congrArg some (Prod.ext hT rfl)⟩

private theorem opening_origin_right_child_subword {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (p : List Bool) (hp : ValidAddress (.inl t) p)
    (hR : ValidAddress (.inl t) (p++[true])) :
    let v := addressVertex (.inl t) p hp
    ∃ (w : FreeGroup (OpeningFoldIndex t)) (S : SL(2,ℝ)),
      (∀ d : ℝ, (QuotientGroup.mk S:PSL2) = (D.chart v)⁻¹*openingFoldHom D d w*D.chart v) ∧
      sendsCorner S 0 2 := by
  let v := addressVertex (.inl t) p hp
  let u := addressVertex (.inl t) (p++[true]) hR
  have hSide : AdjacentSides (.inl t) v 2 u 0 :=
    ⟨rfl,p++[true],rfl,Or.inr ⟨p,true,rfl,rfl,rfl⟩⟩
  cases hTrace : trace (.inl t) (p++[true]) with
  | none => simp [ValidAddress,hTrace] at hR
  | some x =>
    obtain ⟨S,a⟩ := x
    cases S with
    | spine k =>
      obtain ⟨T,b,hOld⟩ := finite_opening_address_trace t (p++[true]) hR
      simp [hTrace] at hOld
    | finite T =>
      obtain ⟨w,S,hExp,hW,hS,hCS⟩ :=
        developed_subtree_connects_root_corners t D T (p++[true]) a hR hTrace
      let m := vertexCentre (.inl t) v 2+vertexCentre (.inl t) u 0
      let M := sideStepSL 2 m
      refine ⟨w,M*S*M⁻¹,?_,conjugate_corner hCS.1 (sideStep_zero 2 m) (sideStep_one 2 m)⟩
      intro d
      rw [hW d]
      exact develop_child_local_word D v u 2 hSide w S hS

private theorem right_child_valid_of_not_leaf {t : FiniteTree}
    (p : List Bool) (hp : ValidAddress (.inl t) p)
    (h : ¬IsLeaf (.inl t) (addressVertex (.inl t) p hp)) :
    ValidAddress (.inl t) (p++[true]) := by
  obtain ⟨T,a,hTrace⟩ := finite_opening_address_trace t p hp
  cases T with
  | nil => exact (h (by simp [IsLeaf,vertexAngles,addressVertex,hTrace,nodeAngles])).elim
  | node ab l r =>
    simp [ValidAddress,FirstCut.trace_append_one,hTrace,nextState]

private theorem complete_opening_origin_corner {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (p : List Bool) (hp : ValidAddress (.inl t) p) (B : SL(2,ℝ))
    (hB : (QuotientGroup.mk B:PSL2) = D.chart (addressVertex (.inl t) p hp))
    (h₀ : openingOriginCornerReachable D B 0) (h₁ : openingOriginCornerReachable D B 1)
    (i : Fin 3) (hi : i ≠ 2 ∨ ¬IsLeaf (.inl t) (addressVertex (.inl t) p hp)) :
    openingOriginCornerReachable D B i := by
  fin_cases i
  · exact h₀
  · exact h₁
  · have hN : ¬IsLeaf (.inl t) (addressVertex (.inl t) p hp) := hi.resolve_left (fun h => h rfl)
    obtain ⟨w,S,hW,hS⟩ := opening_origin_right_child_subword D p hp (right_child_valid_of_not_leaf p hp hN)
    obtain ⟨w₀,A₀,hA₀,hC₀⟩ := h₀
    refine ⟨w*w₀,B*S*B⁻¹*A₀,?_,?_⟩
    · intro d
      rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,
        hB,hW d,hA₀ d,map_mul]
      group
    · change sendsCorner (B⁻¹*(B*S*B⁻¹*A₀)) 0 2
      rw [show B⁻¹*(B*S*B⁻¹*A₀) = S*(B⁻¹*A₀) by group]
      exact corner_mul hS hC₀

private theorem actual_opening_origin_corners_developed {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (p : List Bool) (hp : ValidAddress (.inl t) p) :
    let v := addressVertex (.inl t) p hp
    ∃ B : SL(2,ℝ), (QuotientGroup.mk B:PSL2) = D.chart v ∧
      ∀ i : Fin 3, (i ≠ 2 ∨ ¬IsLeaf (.inl t) v) → openingOriginCornerReachable D B i := by
  induction p using List.reverseRecOn with
  | nil =>
    let r := rootVertex (.inl t)
    let v := addressVertex (.inl t) [] hp
    let m := vertexCentre (.inl t) r 0+vertexCentre (.inl t) v 0
    let B := 1 * sideStepSL 0 m
    have he : AdjacentSides (.inl t) r 0 v 0 := ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    have hB : (QuotientGroup.mk B:PSL2) = D.chart v := by
      rw [chart_step D _ _ _ _ he]
      simp only [B,QuotientGroup.mk_mul,QuotientGroup.mk_one,sideStepSL_projects,r,D.root_chart,m]
    obtain ⟨w,Q,hExp,hQ,hFix⟩ := actual_non_target_origin_return_word t D
    have hCQ : sendsCorner Q 1 0 := by
      refine ⟨Q 1 0+Q 1 1,?_,?_⟩
      · intro h
        have h1 : Q 0 1 = -Q 0 0 := by linarith only [hFix]
        have h2 : Q 1 1 = -Q 1 0 := by linarith only [h]
        have hDet := Q.property
        rw [Matrix.det_fin_two] at hDet
        change Q 0 0*Q 1 1-Q 0 1*Q 1 0 = 1 at hDet
        rw [h1,h2] at hDet
        linarith only [hDet]
      · ext i
        fin_cases i <;> simp [cornerColumn,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hFix]
    have hParent₀ : openingOriginCornerReachable D 1 0 := by
      refine ⟨1,1,fun _ => by simp,1,one_ne_zero,?_⟩
      simp
    have hParent₁ : openingOriginCornerReachable D 1 1 := by
      refine ⟨w⁻¹,Q⁻¹,fun d => by rw [map_inv,hQ,QuotientGroup.mk_inv],?_⟩
      simpa only [inv_one,one_mul] using corner_inv hCQ
    refine ⟨B,hB,complete_opening_origin_corner D [] hp B hB ?_ ?_⟩
    · exact opening_origin_corner_advance_zero D 1 0 m hParent₁
    · exact opening_origin_corner_advance_one D 1 0 m hParent₀
  | append_singleton p b ih =>
    have hp₀ := validAddress_of_snoc hp
    let v := addressVertex (.inl t) p hp₀
    let u := addressVertex (.inl t) (p++[b]) hp
    let j := childSide b
    let m := vertexCentre (.inl t) v j+vertexCentre (.inl t) u 0
    have hSide : AdjacentSides (.inl t) v j u 0 := ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
    obtain ⟨B,hB,hCorners⟩ := ih hp₀
    have hN : ¬IsLeaf (.inl t) v := by
      intro hl
      obtain ⟨T,a,hTrace⟩ := finite_opening_address_trace t p hp₀
      cases T with
      | nil => simp [ValidAddress,FirstCut.trace_append_one,hTrace,nextState] at hp
      | node ab l r => simp [IsLeaf,vertexAngles,v,addressVertex,hTrace,nodeAngles] at hl
    let B' := B*sideStepSL j m
    have hB' : (QuotientGroup.mk B':PSL2) = D.chart u := by
      rw [chart_step D _ _ _ _ hSide]
      simp only [B',QuotientGroup.mk_mul,hB,sideStepSL_projects,m,v]
    refine ⟨B',hB',complete_opening_origin_corner D (p++[b]) hp B' hB' ?_ ?_⟩
    · exact opening_origin_corner_advance_zero D B j m (hCorners (j+1) (Or.inr hN))
    · exact opening_origin_corner_advance_one D B j m (hCorners j (Or.inr hN))

/-- Both finite ideal endpoints of any original developed terminal
side lie on the same orbit of the actual left origin. The words
transport the endpoints identically at every positive strength. -/
theorem actual_opening_non_target_leaf_endpoints_in_origin_orbit
    (t : FiniteTree) (D : DevelopingAtlas (.inl t)) (p : List Bool) (hp : ValidAddress (.inl t) p) :
    let v := addressVertex (.inl t) p hp
    ∃ B : SL(2,ℝ), (QuotientGroup.mk B:PSL2) = D.chart v ∧
      ∀ j : Fin 2, ∃ (w : FreeGroup (OpeningFoldIndex t)) (A : SL(2,ℝ)),
        (∀ d : ℝ, (QuotientGroup.mk A:PSL2) = openingFoldHom D d w) ∧
        ∃ a : ℝ, a ≠ 0 ∧ (B⁻¹*A).val.mulVec ![0,1] = a • ![(j.val:ℝ),1] := by
  obtain ⟨B,hB,hCorners⟩ := actual_opening_origin_corners_developed D p hp
  refine ⟨B,hB,?_⟩
  intro j
  fin_cases j
  · obtain ⟨w,A,hW,a,ha,hA⟩ := hCorners 0 (Or.inl (by decide))
    exact ⟨w,A,hW,a,ha,by simpa [cornerColumn] using hA⟩
  · obtain ⟨w,A,hW,a,ha,hA⟩ := hCorners 1 (Or.inl (by decide))
    exact ⟨w,A,hW,a,ha,by simpa [cornerColumn] using hA⟩

end WP.V5.Brownian.BC.OpeningHead
