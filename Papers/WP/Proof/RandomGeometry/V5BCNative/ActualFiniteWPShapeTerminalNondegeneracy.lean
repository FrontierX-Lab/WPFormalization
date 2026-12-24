import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeOriginalTerminalRelation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCuspCoordinateSeparation

/-! The independent terminal matrices and the final trace equation are
nondegenerate at every original strict finite shape. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open Matrix
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CuspFourier
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead FiniteForestCoding SideDevelopment

private theorem positive_atlas_conjugate {Γ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Γ n) (i : Fin n) (C : SL(2, ℝ))
    (hTrace : Matrix.trace C.val = 2) (hProj : project C = (S.peripheral.generator i : PSL2)) :
    let Q := S.atlas.scaling (S.labels i)
    C = Q * unipotent 1 * Q⁻¹ := by
  intro Q
  let _ := S.discrete
  let _ := S.free
  let g := S.atlas.generator (S.labels i)
  have hG : project (g : SL(2, ℝ)) = project C := by
    rw [hProj]
    change (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = _
    rw [S.lift.projects,S.generator_eq]
  have hN : project (Q⁻¹ * (g : SL(2, ℝ)) * Q) = project (unipotent 1) := by
    rcases atlas_generator_signed_frame S.lift.group S.atlas (S.labels i) with h | h
    · exact congrArg project h
    · rw [show Q⁻¹ * (g : SL(2, ℝ)) * Q = -(unipotent 1) from h]
      exact WP.V5.Local.BorderedWP.TraceCoordinates.projective_class_neg_eq _
  have hC : project C = project (Q * unipotent 1 * Q⁻¹) := by
    rw [project.map_mul,project.map_mul,←hN,←project.map_mul,←project.map_mul]
    convert hG.symm using 1
    apply congrArg project
    group
  rcases sl2_eq_or_eq_neg_of_projective_eq _ _ hC.symm with he | he
  · exact he
  · have h := hTrace
    rw [he,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,trace_conjugate] at h
    norm_num [unipotent,Matrix.trace_fin_two] at h

theorem actual_finite_shape_positive_terminal_trace (s : Shape)
    (z : Coordinates s) (j : LeafIndex s) :
    Matrix.trace (actualFiniteShapeRelativeWordSL s z (FreeGroup.of j)).val = 2 := by
  obtain ⟨Q,hQ⟩ := actual_finite_shape_relative_leaf_sl_conjugate s z j
  rw [hQ,trace_conjugate]
  norm_num [leafTranslationSL,Matrix.trace_fin_two]

private theorem normalized_root_unit_first_entry {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))] :
    finiteOriginUnitRootFrameSL ⟨⟨s, x⟩, hx⟩ 0 0 = 0 := by
  unfold finiteOriginUnitRootFrameSL finiteOriginRawRootFrameSL
  simp [Matrix.SpecialLinearGroup.coe_mul,sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two,
    diagonal_val]

private theorem finite_terminal_labelled {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : LeafNodeIndex s) :
    ∃ j : Fin (s.numLeaves + 2), j ≠ 0 ∧ j ≠ Fin.last (s.numLeaves + 1) ∧
      project (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s x)
        (FreeGroup.of (.inr i))) = (R.val.cusps.peripheral.generator j : PSL2) := by
  let b := actualLeafIndexEquiv ⟨s, x⟩ (.inr i)
  let k := R.val.leafLabels.symm b
  refine ⟨k.castSucc,?_ ,Fin.castSucc_ne_last k,?_⟩
  · intro he
    have hk : k = 0 := Fin.castSucc_injective _ (by simpa only [Fin.castSucc_zero] using he)
    have hb : b.val = rootVertex (.inl (⟨s, x⟩ : FiniteTree)) := by
      rw [←R.val.leafLabels.apply_symm_apply b]
      change (R.val.leafLabels k).val = _
      rw [hk,R.val.rootLabel]
    have h := congrArg Subtype.val hb
    change some _ = none at h
    cases h
  · rw [actual_finite_shape_relative_word_projects s x hx R.val,
      actual_finite_shape_word_equiv_leaf]
    change foldGenerator R.val.geometry.atlas b.val =
      (R.val.cusps.peripheral.generator k.castSucc : PSL2)
    have he := R.val.leaf_generator k
    change (R.val.cusps.peripheral.generator k.castSucc : PSL2) = _ at he
    rw [he,R.val.leafLabels.apply_symm_apply]

private theorem root_positive_atlas_upper {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    let S := R.val.cusps
    (S.atlas.scaling (S.labels 0)) 1 0 = 0 := by
  intro S
  have hRoot : project leafTranslationSL = (S.peripheral.generator 0 : PSL2) := by
    have h := R.val.leaf_generator 0
    rw [R.val.rootLabel,foldGenerator,R.val.geometry.atlas.root_chart,one_mul,inv_one,mul_one] at h
    exact h.symm
  have h := positive_atlas_conjugate S 0 leafTranslationSL
    (by norm_num [leafTranslationSL,Matrix.trace_fin_two]) hRoot
  have he := congrArg (fun M : SL(2, ℝ) => M 1 0) h
  have hZero : leafTranslationSL 1 0 = 0 := rfl
  rw [hZero,actual_finite_wp_positive_cusp_lower_entry] at he
  have ht : (S.atlas.scaling (S.labels 0) 1 0)^2 = 0 := by linarith only [he]
  by_contra he
  exact (pow_ne_zero 2 he) ht

/-- Every non-artificial terminal's real coordinate is finite and has the actual
positive unipotent sign in the original root gauge. -/
theorem actual_finite_shape_terminal_lower_entry_neg {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) (i : LeafNodeIndex s) :
    actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s x)
      (FreeGroup.of (.inr i)) 1 0 < 0 := by
  let S := R.val.cusps
  let C := actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s x)
    (FreeGroup.of (.inr i))
  obtain ⟨j,hj,_,hProj⟩ := finite_terminal_labelled x hx R i
  let A := S.atlas.scaling (S.labels 0)
  let B := S.atlas.scaling (S.labels j)
  have hA : A 1 0 = 0 := root_positive_atlas_upper x hx R
  have hB : B 1 0 ≠ 0 := by
    intro hb
    apply actual_finite_wp_distinct_cusp_normalized_entry S 0 j hj.symm 1
    change (A⁻¹ * ((1 : S.lift.group) : SL(2, ℝ))⁻¹ * B) 1 0 = 0
    simp [inv_one,mul_one,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two,hA,hb]
  have hC : C = B * unipotent 1 * B⁻¹ :=
    positive_atlas_conjugate S j C (actual_finite_shape_positive_terminal_trace s _ (.inr i)) hProj
  change C 1 0 < 0
  rw [hC,actual_finite_wp_positive_cusp_lower_entry]
  exact neg_lt_zero.mpr (sq_pos_of_ne_zero hB)

private theorem unit_terminal_slope (Q : SL(2, ℝ)) :
    let C := Q * unipotent 1 * Q⁻¹
    C 0 0 + C 0 1 - (C 1 0 + C 1 1) = (Q 0 0-Q 1 0)^2 := by
  intro C
  simp [C,unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

/-- The exact last-terminal trace coefficient is nonzero because the
omitted terminal's cusp is distinct from the translated original origin cusp. -/
theorem actual_finite_shape_terminal_trace_slope_ne_zero {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩) :
    actualFiniteWPLastTerminalTraceSlope (actualFiniteShapeRelativeWordSL s
      (bcFiniteForestLogLambdaRatios s x) (actualFiniteShapePrefixWord s)) ≠ 0 := by
  let S := R.val.cusps
  let Z := bcFiniteForestLogLambdaRatios s x
  let P := actualFiniteShapeRelativeWordSL s Z (actualFiniteShapePrefixWord s)
  let j₀ := actualFiniteShapeRightmostTerminal s
  let C := actualFiniteShapeRelativeWordSL s Z (FreeGroup.of (.inr j₀))
  let i := Fin.last (s.numLeaves + 1)
  let g := S.atlas.generator (S.labels 0)
  obtain ⟨j,_,hj,hProj⟩ := finite_terminal_labelled x hx R j₀
  let A := S.atlas.scaling (S.labels i)
  let B := S.atlas.scaling (S.labels j)
  have hA : A 0 0 = 0 := by
    change S.atlas.scaling (S.labels i) 0 0 = 0
    rw [show S.atlas.scaling (S.labels i) = finiteOriginUnitRootFrameSL ⟨⟨s, x⟩, hx⟩
      from R.property.2]
    exact normalized_root_unit_first_entry x hx
  have hG : project (g : SL(2, ℝ)) = project leafTranslationSL := by
    have he := R.val.leaf_generator 0
    rw [R.val.rootLabel,foldGenerator,R.val.geometry.atlas.root_chart,one_mul,inv_one,mul_one] at he
    change (QuotientGroup.mk (g : SL(2, ℝ)) : PSL2) = _
    rw [S.lift.projects,←S.generator_eq]
    exact he
  have hB : B 0 0 ≠ B 1 0 := by
    intro hb
    apply actual_finite_wp_distinct_cusp_normalized_entry S i j hj.symm g
    have hLower : (A⁻¹ * leafTranslationSL⁻¹ * B) 1 0 = 0 := by
      simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,hA,leafTranslationSL]
      norm_num [hb]
    change (A⁻¹ * (g : SL(2, ℝ))⁻¹ * B) 1 0 = 0
    rcases sl2_eq_or_eq_neg_of_projective_eq _ _ hG.symm with h | h
    · rwa [h]
    · rw [h,specialLinear_inv_neg,mul_neg,neg_mul]
      change -((A⁻¹ * leafTranslationSL⁻¹ * B) 1 0) = 0
      rw [hLower,neg_zero]
  have hC := positive_atlas_conjugate S j C
    (actual_finite_shape_positive_terminal_trace s Z (.inr j₀)) hProj
  have hS : C 0 0 + C 0 1 - (C 1 0 + C 1 1) ≠ 0 := by
    rw [hC,unit_terminal_slope]
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hB)).ne'
  obtain ⟨positive,hWord⟩ := actual_finite_shape_original_terminal_relation x hx R.val
  change actualFiniteWPLastTerminalTraceSlope P ≠ 0
  rw [actual_finite_wp_last_terminal_slope_at_actual_word _ _ _ hWord]
  cases positive
  · change (-C) 0 0 + (-C) 0 1 - ((-C) 1 0 + (-C) 1 1) ≠ 0
    simp only [Matrix.SpecialLinearGroup.coe_neg,Matrix.neg_apply]
    intro h
    exact hS (by linarith only [h])
  · exact hS

end WP.V5.Brownian.BC.FiniteForestGeometry
