import Papers.WP.Proof.Geometry.ActualReflectionProperAction

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

lemma wall_point_other_positive (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C) (hij : i ≠ j)
    (x : ℍ) (hx : x ∈ j.val) : 0 < ((wallFrame C o ho i)⁻¹ • x).re := by
  have hxC := hc.frontier_subset (j.property.choose_spec.2 hx)
  have hle := wall_inside_nonneg C hconv o ho i x hxC
  apply lt_of_le_of_ne hle
  intro he
  have hxi : x ∈ i.val := (wallFrame_spec C o ho i).1 ▸
    (frame_axis_iff (wallFrame C o ho i) x).mpr he.symm
  exact Set.disjoint_left.mp (boundaryWall_disjoint C hgeo i j hij) hxi hx

/-- A single real reflection can remain in the closed original C only by fixing its own wall. -/
lemma wallReflection_closed_cases (C : Set ℍ) (hconv : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (x : ℍ) (hx : x ∈ C) :
    wallReflection C o ho i • x ∈ wallOutside C o ho i ∨
      (x ∈ i.val ∧ wallReflection C o ho i • x = x) := by
  have hle := wall_inside_nonneg C hconv o ho i x hx
  rcases hle.eq_or_lt with he | hpos
  · right
    have hxaxis := (frame_axis_iff (wallFrame C o ho i) x).mpr he.symm
    exact ⟨(wallFrame_spec C o ho i).1 ▸ hxaxis,
      (reflectionLift_action _ x).trans ((frameReflection_fixed_iff _ x).mpr hxaxis)⟩
  · left
    change ((wallFrame C o ho i)⁻¹ • (wallReflection C o ho i • x)).re < 0
    rw [wallReflection, reflectionLift_action, frameReflection_coordinate]
    exact neg_neg_of_pos hpos

/-- The only closed-C exception is a one-letter word fixing that original wall point. -/
theorem wallWord_closed_cases (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (w : List (BoundaryWall C))
    (hw : List.IsChain (· ≠ ·) (i :: w)) (x : ℍ) (hx : x ∈ C) :
    wallWord C o ho (i :: w) • x ∈ wallOutside C o ho i ∨
      (w = [] ∧ x ∈ i.val ∧ wallWord C o ho (i :: w) • x = x) := by
  induction w generalizing i with
  | nil =>
    simpa only [wallWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, true_and] using wallReflection_closed_cases C hconv o ho i x hx
  | cons j w ih =>
    have hh := List.isChain_cons_cons.mp hw
    left
    rcases ih j hh.2 with htail | ⟨_hw, hxj, he⟩
    · have hout := wallReflection_pingpong C hc hconv hgeo o ho i j hh.1
        ⟨wallWord C o ho (j :: w) • x, htail, rfl⟩
      simpa only [wallWord, List.map_cons, List.prod_cons, mul_smul] using! hout
    · have hpos := wall_point_other_positive C hc hconv hgeo o ho i j hh.1 x hxj
      have hout : wallReflection C o ho i • x ∈ wallOutside C o ho i := by
        change ((wallFrame C o ho i)⁻¹ • (wallReflection C o ho i • x)).re < 0
        rw [wallReflection, reflectionLift_action, frameReflection_coordinate]
        exact neg_neg_of_pos hpos
      have hh : wallReflection C o ho i • (wallWord C o ho (j :: w) • x) ∈
          wallOutside C o ho i := by
        rw [he]
        exact hout
      simpa only [wallWord, List.map_cons, List.prod_cons, mul_smul] using! hh

theorem wallWord_two_closed_outside (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i j : BoundaryWall C) (w : List (BoundaryWall C))
    (hw : List.IsChain (· ≠ ·) (i :: j :: w)) (x : ℍ) (hx : x ∈ C) :
    wallWord C o ho (i :: j :: w) • x ∈ wallOutside C o ho i := by
  rcases wallWord_closed_cases C hc hconv hgeo o ho i (j :: w) hw x hx with h | h
  · exact h
  · exact (List.cons_ne_nil _ _ h.1).elim

/-- Positive determinant overlap on ANY original closed-C point is already an old stabilizer. -/
theorem wallGenerated_even_overlap (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (hi : Invariant Γ C)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (hd : A.det = 1)
    (x : ℍ) (hx : x ∈ C) (hAx : A • x ∈ C) :
    ∃ γ : Γ, A = Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)) := by
  obtain ⟨w, γ, hw, he⟩ := wallGenerated_normal_form Γ C hi hconv o ho A hA
  cases w with
  | nil => exact ⟨γ, by simpa only [wallWord, List.map_nil, List.prod_nil, one_mul] using he⟩
  | cons i w =>
    have hxγ : (γ : SL(2, ℝ)) • x ∈ C := hi γ x hx
    rcases wallWord_closed_cases C hc hconv hgeo o ho i w hw _ hxγ with hout | hfix
    · have hh : wallWord C o ho (i :: w) • ((γ : SL(2, ℝ)) • x) ∈ C := by
        simpa only [he, mul_smul, MulAction.compHom_smul_def] using! hAx
      exact (Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hout hh).elim
    · have hdet : A.det = -1 := by
        rw [he, hfix.1]
        simp only [wallWord, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, map_mul, Matrix.SpecialLinearGroup.det_mapGL, mul_one,
          wallReflection, reflectionLift_det]
      have hn : (1 : ℝˣ) ≠ -1 := by norm_num
      exact (hn (hd.symm.trans hdet)).elim

/-- The full stabilizer of any C point consists only of identity or its genuine wall reflection. -/
theorem wallGenerated_fixed_closed (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) (x : ℍ) (hx : x ∈ C) (hfix : A • x = x) :
    A = 1 ∨ ∃ i : BoundaryWall C, A = wallReflection C o ho i ∧ x ∈ i.val := by
  obtain ⟨w, γ, hw, he⟩ := wallGenerated_normal_form Γ C hi hconv o ho A hA
  cases w with
  | nil =>
    left
    have hγfix : γ • x = x := by
      simpa only [he, wallWord, List.map_nil, List.prod_nil, one_mul,
        MulAction.compHom_smul_def, Subgroup.smul_def] using! hfix
    have hγ : γ = 1 := IsCancelSMul.eq_one_of_smul hγfix
    simpa only [hγ, wallWord, List.map_nil, List.prod_nil, one_mul,
      Subgroup.coe_one, map_one] using he
  | cons i w =>
    have hxγ : (γ : SL(2, ℝ)) • x ∈ C := hi γ x hx
    have hwe : wallWord C o ho (i :: w) • ((γ : SL(2, ℝ)) • x) = x := by
      simpa only [he, mul_smul, MulAction.compHom_smul_def] using! hfix
    rcases wallWord_closed_cases C hc hconv hgeo o ho i w hw _ hxγ with hout | hclosed
    · exact (Set.disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i)
        hout (hwe.symm ▸ hx)).elim
    · have hγfix : γ • x = x := hclosed.2.2.symm.trans hwe
      have hγ : γ = 1 := IsCancelSMul.eq_one_of_smul hγfix
      right
      refine ⟨i, ?_, ?_⟩
      · simp only [he, hclosed.1, hγ, wallWord, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, Subgroup.coe_one, map_one]
      · simpa only [hγ, Subgroup.coe_one, one_smul] using! hclosed.2.1

end WP.Geometry.HyperbolicModel.ConvexDomain
