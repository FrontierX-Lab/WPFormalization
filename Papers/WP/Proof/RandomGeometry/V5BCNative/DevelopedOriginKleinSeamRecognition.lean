import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactClassification

/-! Reversed physical ideal endpoints recover genuine original atlas
incidence at every developed cubic side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- An oriented actual atlas side has at most one opposite developed
tile with the reversed physical ideal endpoints. -/
theorem actual_origin_opposite_atlas_tile_unique (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A B C : Vertex (.inl t.val) × R.cusps.lift.group)
    (j k l : Fin 3) :
    let G := finiteOriginKleinTileCorner t R A
    let H := finiteOriginKleinTileCorner t R B
    let I := finiteOriginKleinTileCorner t R C
    G j = H (k + 1) → G (j + 1) = H k →
    G j = I (l + 1) → G (j + 1) = I l →
    B = C := by
  intro G H I hB₀ hB₁ hC₀ hC₁
  let q := (1/2 : ℝ) • G j + (1/2 : ℝ) • G (j + 1)
  have hNe : G j ≠ G (j + 1) := by
    intro h
    have hPos : 0 < orient (G j) (G (j + 1)) (G (j + 2)) :=
      finiteOriginKleinTileCorner_orient_pos t R A j
    simp [h,orient] at hPos
  have hBall : q ∈ ball (0 : ℂ) 1 :=
    klein_ideal_midpoint_mem_ball (finiteOriginKleinTileCorner_norm t R A j)
      (finiteOriginKleinTileCorner_norm t R A (j + 1)) hNe
  have hMid : q ∈ finiteOriginKleinAtlasTile t R A := by
    rw [finiteOriginKleinAtlasTile_eq_three_corners t R A j]
    refine ⟨hBall,?_⟩
    apply convex_convexHull ℝ ({G j,G (j + 1),G (j + 2)} : Set ℂ)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · norm_num
    · norm_num
    · norm_num
  have hSide : orient (G j) (G (j + 1)) q = 0 := by
    unfold q
    simp only [orient_combo (G j) (G (j + 1)) (G j) (G (j + 1))
      (1 / 2) (1 / 2) (by norm_num), orient_self_left, orient_self_right, mul_zero,
      add_zero]
  obtain ⟨r,hr,hNearB⟩ :=
    finiteOriginKleinAtlasTile_side_neighborhood t R A B j k hB₀ hB₁ hMid hSide
  obtain ⟨s,hs,hNearC⟩ :=
    finiteOriginKleinAtlasTile_side_neighborhood t R A C j l hC₀ hC₁ hMid hSide
  have hqB : q ∈ finiteOriginKleinAtlasTile t R B :=
    (hNearB q (mem_ball_self hr) hBall).2.mpr hSide.le
  let U := ball q r ∩ ball q s
  have hU : IsOpen U := isOpen_ball.inter isOpen_ball
  have hqU : q ∈ U := ⟨mem_ball_self hr,mem_ball_self hs⟩
  let V := U ∩ interior (finiteOriginKleinAtlasTile t R B)
  obtain ⟨p,hp⟩ : V.Nonempty := mem_closure_iff.mp
    (subset_closure_finiteOriginKleinAtlasTile_interior t R B hqB) U hU hqU
  have hV : V ⊆ finiteOriginKleinAtlasTile t R C := by
    intro x hx
    have hxB := interior_subset hx.2
    have hxD : x ∈ ball (0 : ℂ) 1 := hxB.1
    exact (hNearC x hx.1.2 hxD).2.mpr ((hNearB x hx.1.1 hxD).2.mp hxB)
  have hpC : p ∈ interior (finiteOriginKleinAtlasTile t R C) :=
    interior_maximal hV (hU.inter isOpen_interior) hp
  by_contra h
  exact Set.disjoint_left.mp (finiteOriginKleinAtlasTiles_interiors_disjoint t R h) hp.2 hpC

/-- The ordered corners of an original developed tile are distinct. -/
theorem finiteOriginKleinTileCorner_injective (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (D : Vertex (.inl t.val) × R.cusps.lift.group) :
    Function.Injective (finiteOriginKleinTileCorner t R D) := by
  let G := finiteOriginKleinTileCorner t R D
  have hO : 0 < orient (G 0) (G 1) (G 2) := finiteOriginKleinTileCorner_orient_pos t R D 0
  have h01 : G 0 ≠ G 1 := fun h => by simp [h,orient] at hO
  have h02 : G 0 ≠ G 2 := fun h => by simp [h,orient] at hO
  have h12 : G 1 ≠ G 2 := fun h => by simp [h,orient] at hO
  intro j k h
  change G j = G k at h
  fin_cases j <;> fin_cases k
  all_goals first
    | rfl
    | exact (h01 h).elim
    | exact (h02 h).elim
    | exact (h12 h).elim
    | exact (h01 h.symm).elim
    | exact (h02 h.symm).elim
    | exact (h12 h.symm).elim

/-- At a cubic side, reversed ideal endpoints recover the literal
finite-tree neighbor with exactly the original common deck translate. -/
theorem actual_origin_cubic_seam_recovers_finite_incidence (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A B : Vertex (.inl t.val) × R.cusps.lift.group)
    (j k : Fin 3) (hA : (vertexAngles (.inl t.val) A.1).isSome)
    (h₀ : finiteOriginKleinTileCorner t R A j = finiteOriginKleinTileCorner t R B (k + 1))
    (h₁ : finiteOriginKleinTileCorner t R A (j + 1) = finiteOriginKleinTileCorner t R B k) :
    B.2 = A.2 ∧ (AdjacentSides (.inl t.val) A.1 j B.1 k ∨
      AdjacentSides (.inl t.val) B.1 k A.1 j) := by
  rcases A with ⟨v,d⟩
  let S := finiteOriginKleinChart t R v
  have hS := finiteOriginKleinChart_mk t R v
  rcases actual_finiteAtlas_side_incidence t.val v j with
    ⟨w,l,hSide⟩ | ⟨w,l,hSide⟩ | ⟨hLeaf,_⟩
  · let T := finiteOriginKleinChart t R w
    have hT := finiteOriginKleinChart_mk t R w
    have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j l hSide
      S T (d : SL(2, ℝ)) hS hT
    have hB := actual_origin_opposite_atlas_tile_unique t R (v,d) B (w,d) j k l
      h₀ h₁ hSeam.1 hSeam.2.1
    rw [hB] at h₀ ⊢
    have hk : k = l := add_right_cancel (finiteOriginKleinTileCorner_injective t R (w,d)
      (h₀.symm.trans hSeam.1))
    exact ⟨rfl,Or.inl (hk.symm ▸ hSide)⟩
  · let T := finiteOriginKleinChart t R w
    have hT := finiteOriginKleinChart_mk t R w
    have hSeam := actual_finite_klein_seam_corners R.geometry.atlas w v l j hSide
      T S (d : SL(2, ℝ)) hT hS
    have hB := actual_origin_opposite_atlas_tile_unique t R (v,d) B (w,d) j k l
      h₀ h₁ hSeam.2.1.symm hSeam.1.symm
    rw [hB] at h₀ ⊢
    have hk : k = l := add_right_cancel (finiteOriginKleinTileCorner_injective t R (w,d)
      (h₀.symm.trans hSeam.2.1.symm))
    exact ⟨rfl,Or.inr (hk.symm ▸ hSide)⟩
  · change vertexAngles (.inl t.val) v = none at hLeaf
    rw [hLeaf] at hA
    exact Bool.noConfusion hA

end WP.V5.Brownian.BC
