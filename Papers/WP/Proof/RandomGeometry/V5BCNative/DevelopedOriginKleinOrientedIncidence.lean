import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSeamRecognition
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCubicTransport

/-! An orientation-preserving marked-origin isometry transports the
original cyclic order of ideal corners and any ordinary cubic seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem fin_three_positive_order (H : Fin 3 → ℂ)
    (hH : ∀ r, 0 < orient (H r) (H (r + 1)) (H (r + 2)))
    {r x y : Fin 3} (h : 0 < orient (H r) (H x) (H y)) :
    x = r + 1 ∧ y = r + 2 := by
  have hCases (r x y : Fin 3) : r = x ∨ r = y ∨ x = y ∨
      (x = r + 1 ∧ y = r + 2) ∨ (x = r + 2 ∧ y = r + 1) := by
    fin_cases r <;> fin_cases x <;> fin_cases y <;> decide
  rcases hCases r x y with hrx | hry | hxy | hGood | ⟨hx, hy⟩
  · simp [hrx, orient] at h
  · simp [hry, orient] at h
  · simp [hxy, orient] at h
  · exact hGood
  · have hSwap (a b c : ℂ) : orient a c b = -orient a b c := by
      calc
        orient a c b = orient c b a := orient_cyclic _ _ _
        _ = -orient b c a := orient_reverse _ _ _
        _ = -orient a b c := by rw [orient_cyclic a b c]
    rw [hx,hy,hSwap] at h
    exact ((neg_neg_of_pos (hH r)).not_gt h).elim

/-- On an actual transported triangle, one matched physical ideal corner
determines the remaining two corners and the directed sides. -/
theorem actual_origin_tile_corner_cyclic_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (A : SL(2, ℝ))
    (D : Vertex (.inl t.val) × R.cusps.lift.group)
    (D' : Vertex (.inl s.val) × S.cusps.lift.group) (j r : Fin 3) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    let G := finiteOriginKleinTileCorner t R D
    let H := finiteOriginKleinTileCorner s S D'
    range H = K '' range G →
    K (G j) = H r →
    K (G (j + 1)) = H (r + 1) ∧ K (G (j + 2)) = H (r + 2) := by
  intro K G H hCorners hStart
  have hOcc (i : Fin 3) : K (G i) ∈ range H := by
    rw [hCorners]
    exact ⟨G i, ⟨i, rfl⟩, rfl⟩
  obtain ⟨x,hx⟩ := hOcc (j + 1)
  obtain ⟨y,hy⟩ := hOcc (j + 2)
  have hNorm (i : Fin 3) : ‖G i‖ ≤ 1 := (finiteOriginKleinTileCorner_norm t R D i).le
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hDet : g.val.det = 1 := A.det_coe
  have hAct := (kleinAction_orient_sign_closed g (G j) (G (j + 1)) (G (j + 2))
    (hNorm j) (hNorm (j + 1)) (hNorm (j + 2))).1
  change (0 < orient (K (G j)) (K (G (j + 1))) (K (G (j + 2)))) ↔
    0 < g.val.det ^ 3 * orient (G j) (G (j + 1)) (G (j + 2)) at hAct
  rw [hDet,one_pow,one_mul,hStart,←hx,←hy] at hAct
  obtain ⟨hx',hy'⟩ := fin_three_positive_order H
    (finiteOriginKleinTileCorner_orient_pos s S D')
    (hAct.mpr (finiteOriginKleinTileCorner_orient_pos t R D j))
  exact ⟨hx.symm.trans (congrArg H hx'),hy.symm.trans (congrArg H hy')⟩

/-- A matched pair of actual developed tiles adjoining a cubic ordinary
side recovers the literal target incidence with a common target deck translate. -/
theorem actual_origin_cubic_ordinary_incidence_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (A : SL(2, ℝ))
    (v w : Vertex (.inl t.val)) (d : R.cusps.lift.group)
    (B C : Vertex (.inl s.val) × S.cusps.lift.group) (j k : Fin 3)
    (hAdj : AdjacentSides (.inl t.val) v j w k ∨ AdjacentSides (.inl t.val) w k v j)
    (hB : (vertexAngles (.inl s.val) B.1).isSome) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let I := finiteOriginKleinTileCorner s S B
    let J := finiteOriginKleinTileCorner s S C
    range I = K '' range G →
    range J = K '' range H →
    ∃ r l : Fin 3, K (G j) = I r ∧ K (H k) = J l ∧ C.2 = B.2 ∧
      (AdjacentSides (.inl s.val) B.1 r C.1 l ∨ AdjacentSides (.inl s.val) C.1 l B.1 r) := by
  intro K G H I J hG hH
  have hRev : G j = H (k + 1) ∧ G (j + 1) = H k := by
    let V := finiteOriginKleinChart t R v
    let W := finiteOriginKleinChart t R w
    rcases hAdj with hAdj | hAdj
    · have h := actual_finite_klein_seam_corners R.geometry.atlas v w j k hAdj V W
        (d : SL(2, ℝ)) (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
      exact ⟨h.1,h.2.1⟩
    · have h := actual_finite_klein_seam_corners R.geometry.atlas w v k j hAdj W V
        (d : SL(2, ℝ)) (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
      exact ⟨h.2.1.symm,h.1.symm⟩
  have hInG : K (G j) ∈ range I := by rw [hG]; exact ⟨G j,⟨j,rfl⟩,rfl⟩
  have hInH : K (H k) ∈ range J := by rw [hH]; exact ⟨H k,⟨k,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := hInG
  obtain ⟨l,hl⟩ := hInH
  have hNextG := (actual_origin_tile_corner_cyclic_transport t s R S A (v,d) B j r hG hr.symm).1
  have hNextH := (actual_origin_tile_corner_cyclic_transport t s R S A (w,d) C k l hH hl.symm).1
  have h₀ : I r = J (l + 1) := hr.trans ((congrArg K hRev.1).trans hNextH)
  have h₁ : I (r + 1) = J l := hNextG.symm.trans ((congrArg K hRev.2).trans hl.symm)
  obtain ⟨hDeck,hSide⟩ := actual_origin_cubic_seam_recovers_finite_incidence s S B C r l hB h₀ h₁
  exact ⟨r,l,hr.symm,hl.symm,hDeck,hSide⟩

end WP.V5.Brownian.BC
