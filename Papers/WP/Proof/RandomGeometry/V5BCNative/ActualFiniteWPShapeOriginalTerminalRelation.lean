import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeTerminalPrefix
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeWordRegularity

/-! The actual shape words satisfy the exact normalized terminal relation
with their literal positive SL folds and the true signed origin width. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead FiniteForestCoding SideDevelopment OriginLevelDictionary

private theorem original_root_frame_zero {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) :
    finiteOriginRawRootFrameSL ⟨⟨s, x⟩, hx⟩ 0 0 = 0 := by
  unfold finiteOriginRawRootFrameSL
  simp [Matrix.SpecialLinearGroup.coe_mul,sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two,
    WP.Geometry.HyperbolicCollar.diagonal_val]

private theorem original_period_word_same_shape {s : Shape} (x : Coordinates s)
    (w : FreeGroup (OpeningFoldIndex ⟨s, x⟩))
    (hW : FreeGroup.map (fun b : OpeningFoldIndex ⟨s, x⟩ => b.val.val) w =
      actualFiniteOrderedLeafWord s [] * FreeGroup.of none) :
    FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩)
      (actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())) = w := by
  have hi : Function.Injective (fun b : OpeningFoldIndex ⟨s, x⟩ => b.val.val) :=
    fun _ _ h => Subtype.ext (Subtype.ext h)
  apply FreeGroup.map_injective hi
  rw [map_mul,map_mul,hW,actual_finite_shape_terminal_word_address]
  rw [FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,FreeGroup.map.of]
  rfl

/-- The realized strict shape satisfies the literal terminal-prefix relation
in the exact root gauge. The only sign is the actual SL lift of the period. -/
theorem actual_finite_shape_original_terminal_relation {s : Shape} (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) [Fintype (Vertex (.inl ⟨s, x⟩))]
    (R : FiniteRealization ⟨s, x⟩) :
    let z := bcFiniteForestLogLambdaRatios s x
    let P := actualFiniteShapeRelativeWordSL s z (actualFiniteShapePrefixWord s)
    let C := actualFiniteShapeRelativeWordSL s z
      (FreeGroup.of (.inr (actualFiniteShapeRightmostTerminal s)))
    let Q := finiteOriginRawRootFrameSL ⟨⟨s, x⟩, hx⟩
    let t := finiteOriginScale ⟨s, x⟩ * Q 1 0 ^ 2
    ∃ positive : Bool, P * (if positive then C else -C) * leafTranslationSL =
      actualFiniteWPLowerUnipotent t := by
  intro z P C Q t
  let D := R.geometry.atlas
  let W := actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())
  let F := finiteRawOriginCornerFrame D (rootVertex (.inl ⟨s, x⟩)) 0
  let S := finiteOriginScale (⟨s, x⟩ : FiniteTree)
  obtain ⟨w,_,hGeom,hWord⟩ := actual_finite_origin_exact_ordered_period ⟨⟨s, x⟩, hx⟩ D
  have hW : (actualFiniteShapeWordEquiv x R W : PSL2) = openingFoldHom D 0 w := by
    change openingFoldHom D 0
      (FreeGroup.freeGroupCongr (actualLeafIndexEquiv ⟨s, x⟩) W) = _
    rw [original_period_word_same_shape x w hWord]
  have hWordSL : actualFiniteShapeRelativeWordSL s z W = P*C*leafTranslationSL := by
    change actualFiniteShapeRelativeWordSL s z
      (actualFiniteShapeTerminalWord s * FreeGroup.of (.inl ())) = _
    rw [actual_finite_shape_terminal_word_eq_prefix]
    simp only [show ∀ w v : FreeGroup (LeafIndex s),
      actualFiniteShapeRelativeWordSL s z (w*v) =
        actualFiniteShapeRelativeWordSL s z w * actualFiniteShapeRelativeWordSL s z v
      from fun w v => (FreeGroup.lift _).map_mul w v, actual_finite_shape_relative_root_sl]
    rfl
  have hQ : project Q = F := finite_origin_raw_root_frame_projects ⟨⟨s, x⟩, hx⟩ D
  have hG : openingFoldHom D 0 w = F*originHorizontalTranslation (-S)*F⁻¹ := by
    change F⁻¹ * openingFoldHom D 0 w * F = originHorizontalTranslation (-S) at hGeom
    rw [←hGeom]
    group
  have hProj : project (P*C*leafTranslationSL) = project (actualFiniteWPLowerUnipotent t) := by
    rw [←hWordSL,show z = bcFiniteForestLogLambdaRatios s x from rfl,
      actual_finite_shape_relative_word_projects s x hx R,hW,hG,←hQ]
    have hLower := actual_finite_wp_lower_unipotent_conjugation Q (-S)
      (original_root_frame_zero x hx)
    change project Q * project (unipotent (-S)) * (project Q)⁻¹ = _
    simpa only [map_mul,map_inv,neg_neg,S,t] using congrArg project hLower
  rcases sl2_eq_or_eq_neg_of_projective_eq _ _ hProj with h | h
  · exact ⟨true,h.symm⟩
  · refine ⟨false,?_⟩
    change P * (-C) * leafTranslationSL = _
    rw [mul_neg,neg_mul,h]

end WP.V5.Brownian.BC.FiniteForestGeometry
