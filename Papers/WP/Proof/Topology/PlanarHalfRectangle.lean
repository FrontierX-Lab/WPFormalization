import Papers.WP.Proof.Topology.PlanarSquareOuterArc

noncomputable section
open Metric Set Schoenflies
open WP.Topology.PlanarSquareSecondCuts WP.Topology.PlanarSquareOuterArc

namespace WP.Topology.PlanarHalfRectangle

def upperMap : Plane ≃ₜ Plane where
  toFun z := Plane.mk (z 0) ((z 1 + 1) / 2)
  invFun z := Plane.mk (z 0) (2 * z 1 - 1)
  left_inv z := by ext i; fin_cases i <;> dsimp <;> ring
  right_inv z := by ext i; fin_cases i <;> dsimp <;> ring
  continuous_toFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop

@[simp] lemma upperMap_symm_zero (z : Plane) : upperMap.symm z 0 = z 0 := rfl
@[simp] lemma upperMap_symm_one (z : Plane) : upperMap.symm z 1 = 2 * z 1 - 1 := rfl

lemma mem_image_homeomorph (F : Plane ≃ₜ Plane) (S : Set Plane) (z : Plane) :
    z ∈ F '' S ↔ F.symm z ∈ S := by
  conv_lhs => rw [← F.apply_symm_apply z]
  exact F.injective.mem_set_image

lemma upperMap_image_modelCurve :
    upperMap '' modelCurve = diameter ∪ threeSides 1 := by
  ext z
  rw [mem_image_homeomorph]
  simp only [modelCurve_eq_sides, mem_union, mem_sideTop, mem_sideLeft,
    mem_sideBottom, mem_sideRight, upperMap_symm_zero, upperMap_symm_one,
    mem_horizontal (show (-1 : ℝ) ≤ 1 by norm_num), mem_threeSides, abs_le]
  norm_num
  constructor
  · rintro ((⟨hy,hx0,hx1⟩ | ⟨hx,hy0,hy1⟩) | (⟨hy,hx0,hx1⟩ | ⟨hx,hy0,hy1⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨by linarith,hx0,hx1⟩))
    · exact Or.inr (Or.inl ⟨hx,by linarith,by linarith⟩)
    · exact Or.inl ⟨by linarith,hx0,hx1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hx,by linarith,by linarith⟩))
  · rintro (⟨hy,hx0,hx1⟩ | ⟨hx,hy0,hy1⟩ | ⟨hy,hx0,hx1⟩ | ⟨hx,hy0,hy1⟩)
    · exact Or.inr (Or.inl ⟨by linarith,hx0,hx1⟩)
    · exact Or.inl (Or.inr ⟨hx,by linarith,by linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith,hx0,hx1⟩)
    · exact Or.inr (Or.inr ⟨hx,by linarith,by linarith⟩)

lemma upperMap_image_openSquare :
    upperMap '' Plane.openSquare 0 1 =
      {z : Plane | -1 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < 1} := by
  ext z
  rw [mem_image_homeomorph]
  simp only [Plane.openSquare_eq_inter, mem_inter_iff, mem_ofPred_eq,
    upperMap_symm_zero, upperMap_symm_one]
  norm_num
  constructor
  · rintro ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
    exact ⟨hx0,hx1,by linarith,by linarith⟩
  · rintro ⟨hx0,hx1,hy0,hy1⟩
    exact ⟨⟨hx0,hx1⟩,⟨by linarith,by linarith⟩⟩

lemma upperMap_image_closedSquare :
    upperMap '' Plane.closedSquare 0 1 =
      {z : Plane | -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1} := by
  ext z
  rw [mem_image_homeomorph]
  simp only [Plane.closedSquare_eq_inter, mem_inter_iff, mem_ofPred_eq,
    upperMap_symm_zero, upperMap_symm_one]
  norm_num
  constructor
  · rintro ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
    exact ⟨hx0,hx1,by linarith,by linarith⟩
  · rintro ⟨hx0,hx1,hy0,hy1⟩
    exact ⟨⟨hx0,hx1⟩,⟨by linarith,by linarith⟩⟩

theorem inside_upper_rectangle : inside (diameter ∪ threeSides 1) =
    {z : Plane | -1 < z 0 ∧ z 0 < 1 ∧ 0 < z 1 ∧ z 1 < 1} := by
  rw [← upperMap_image_modelCurve, ← PlanarSquareNormalization.image_inside,
    inside_modelCurve, upperMap_image_openSquare]

theorem closed_upper_rectangle : (diameter ∪ threeSides 1) ∪ inside (diameter ∪ threeSides 1) =
    {z : Plane | -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ 1} := by
  rw [← upperMap_image_modelCurve, ← PlanarSquareNormalization.image_inside,
    ← Set.image_union, modelCurve_union_inside, upperMap_image_closedSquare]


lemma neg_image_upper_curve :
    (Homeomorph.neg Plane) '' (diameter ∪ threeSides 1) = diameter ∪ threeSides (-1) := by
  ext z
  rw [mem_image_homeomorph]
  simp only [mem_union, mem_horizontal (show (-1 : ℝ) ≤ 1 by norm_num), mem_threeSides]
  change ((-z 1 = 0 ∧ -1 ≤ -z 0 ∧ -z 0 ≤ 1) ∨
    (-z 0 = -1 ∧ -z 1 ∈ Icc (min 0 1) (max 0 1)) ∨
    (-z 1 = 1 ∧ -z 0 ∈ Icc (-1) 1) ∨
    (-z 0 = 1 ∧ -z 1 ∈ Icc (min 0 1) (max 0 1))) ↔ _
  norm_num
  grind

theorem inside_lower_rectangle : inside (diameter ∪ threeSides (-1)) =
    {z : Plane | -1 < z 0 ∧ z 0 < 1 ∧ -1 < z 1 ∧ z 1 < 0} := by
  rw [← neg_image_upper_curve, ← PlanarSquareNormalization.image_inside]
  ext z
  rw [mem_image_homeomorph, inside_upper_rectangle]
  change (-1 < -z 0 ∧ -z 0 < 1 ∧ 0 < -z 1 ∧ -z 1 < 1) ↔ _
  constructor <;> rintro ⟨hx0,hx1,hy0,hy1⟩ <;> constructor
  all_goals repeat' constructor
  all_goals linarith

theorem closed_lower_rectangle : (diameter ∪ threeSides (-1)) ∪
    inside (diameter ∪ threeSides (-1)) =
    {z : Plane | -1 ≤ z 0 ∧ z 0 ≤ 1 ∧ -1 ≤ z 1 ∧ z 1 ≤ 0} := by
  rw [← neg_image_upper_curve, ← PlanarSquareNormalization.image_inside, ← Set.image_union]
  ext z
  rw [mem_image_homeomorph, closed_upper_rectangle]
  change (-1 ≤ -z 0 ∧ -z 0 ≤ 1 ∧ 0 ≤ -z 1 ∧ -z 1 ≤ 1) ↔ _
  constructor <;> rintro ⟨hx0,hx1,hy0,hy1⟩ <;> constructor
  all_goals repeat' constructor
  all_goals linarith

end WP.Topology.PlanarHalfRectangle
