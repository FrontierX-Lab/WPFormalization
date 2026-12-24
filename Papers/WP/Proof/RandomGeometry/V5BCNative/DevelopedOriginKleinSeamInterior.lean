import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinOrientedIncidence

/-! Opposite tiles along a matched directed side have a common transported
interior, including when their ideal third vertices are not yet known. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

set_option maxHeartbeats 1600000 in
-- The two actual local half disks overlap on the transported opposite side.
/-- The genuine tiles on the opposite side of a transported directed
seam have overlapping interiors after the original Klein action. -/
theorem actual_origin_opposite_tile_interiors_overlap (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (A : SL(2, ℝ))
    (D B : Vertex (.inl t.val) × R.cusps.lift.group)
    (E C : Vertex (.inl s.val) × S.cusps.lift.group)
    (j k r l : Fin 3) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    let G := finiteOriginKleinTileCorner t R D
    let H := finiteOriginKleinTileCorner t R B
    let I := finiteOriginKleinTileCorner s S E
    let J := finiteOriginKleinTileCorner s S C
    G j = H (k + 1) → G (j + 1) = H k →
    I r = J (l + 1) → I (r + 1) = J l →
    range I = K '' range G → K (G j) = I r →
    ∃ p ∈ interior (finiteOriginKleinAtlasTile t R B),
      K p ∈ interior (finiteOriginKleinAtlasTile s S C) := by
  intro K G H I J h₀ h₁ h₀' h₁' hRange hStart
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hEnd := (actual_origin_tile_corner_cyclic_transport t s R S A D E j r hRange hStart).1
  change K (G (j + 1)) = I (r + 1) at hEnd
  let q := (1 / 2 : ℝ) • G j + (1 / 2 : ℝ) • G (j + 1)
  have hNe : G j ≠ G (j + 1) := by
    intro h
    have hPos := finiteOriginKleinTileCorner_orient_pos t R D j
    change 0 < orient (G j) (G (j + 1)) (G (j + 2)) at hPos
    simp [h,orient] at hPos
  have hNorm (i : Fin 3) : ‖G i‖ ≤ 1 := (finiteOriginKleinTileCorner_norm t R D i).le
  have hqB : q ∈ ball (0 : ℂ) 1 :=
    klein_ideal_midpoint_mem_ball (finiteOriginKleinTileCorner_norm t R D j)
      (finiteOriginKleinTileCorner_norm t R D (j + 1)) hNe
  have hqD : q ∈ finiteOriginKleinAtlasTile t R D := by
    rw [finiteOriginKleinAtlasTile_eq_three_corners t R D j]
    refine ⟨hqB,?_⟩
    apply convex_convexHull ℝ ({G j,G (j + 1),G (j + 2)} : Set ℂ)
    · exact subset_convexHull ℝ _ (by simp)
    · exact subset_convexHull ℝ _ (by simp)
    · norm_num
    · norm_num
    · norm_num
  have hqSide : orient (G j) (G (j + 1)) q = 0 := by
    unfold q
    simp only [orient_combo (G j) (G (j + 1)) (G j) (G (j + 1))
      (1 / 2) (1 / 2) (by norm_num),orient_self_left,orient_self_right,mul_zero,add_zero]
  have hSigns (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) :
      (0 < orient (I r) (I (r + 1)) (K x) ↔ 0 < orient (G j) (G (j + 1)) x) ∧
      (orient (I r) (I (r + 1)) (K x) < 0 ↔ orient (G j) (G (j + 1)) x < 0) := by
    have hxN : ‖x‖ ≤ 1 := le_of_lt (by simpa only [mem_ball,dist_zero_right] using hx)
    have hg : g.val.det = 1 := A.det_coe
    have h := kleinAction_orient_sign_closed g (G j) (G (j + 1)) x (hNorm j) (hNorm (j + 1)) hxN
    change (_ < orient (K (G j)) (K (G (j + 1))) (K x) ↔ _) ∧
      (orient (K (G j)) (K (G (j + 1))) (K x) < _ ↔ _) at h
    simpa only [hStart,hEnd,hg,one_pow,one_mul] using h
  have hq'E : K q ∈ finiteOriginKleinAtlasTile s S E := by
    rw [←actual_origin_klein_atlas_tile_transport_of_corners t s R S A D E hRange]
    exact ⟨q,hqD,rfl⟩
  have hq'Side : orient (I r) (I (r + 1)) (K q) = 0 := by
    have h := hSigns q hqB
    rw [hqSide] at h
    exact le_antisymm (le_of_not_gt fun hn => (lt_irrefl _) (h.1.mp hn))
      (le_of_not_gt fun hn => (lt_irrefl _) (h.2.mp hn))
  obtain ⟨δ,hδ,hδNear⟩ := finiteOriginKleinAtlasTile_side_neighborhood t R D B j k h₀ h₁ hqD hqSide
  obtain ⟨ε,hε,hεNear⟩ :=
    finiteOriginKleinAtlasTile_side_neighborhood s S E C r l h₀' h₁' hq'E hq'Side
  have hqIn : q ∈ finiteOriginKleinAtlasTile t R B :=
    (hδNear q (mem_ball_self hδ) hqB).2.mpr hqSide.le
  have hKCont : ContinuousAt K q :=
    (continuousOn_kleinAction_closedDisk g q (ball_subset_closedBall hqB)).continuousAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hqB) ball_subset_closedBall)
  obtain ⟨η,hη,hηNear⟩ := Metric.mem_nhds_iff.mp
    (hKCont (isOpen_ball.mem_nhds (mem_ball_self hε : K q ∈ ball (K q) ε)))
  obtain ⟨p,hpη,hpB⟩ := mem_closure_iff.mp
    (subset_closure_finiteOriginKleinAtlasTile_interior t R B hqIn)
    (ball q η) isOpen_ball (mem_ball_self hη)
  have hpD : p ∈ ball (0 : ℂ) 1 := (interior_subset hpB).1
  have hHNe : H k ≠ H (k + 1) := fun h => hNe (h₀.trans (h.symm.trans h₁.symm))
  have hSub : finiteOriginKleinAtlasTile t R B ⊆ {x | 0 ≤ orient (H k) (H (k + 1)) x} := by
    intro x hx
    rw [finiteOriginKleinAtlasTile_eq_three_corners t R B k] at hx
    have hPos := finiteOriginKleinTileCorner_orient_pos t R B k
    exact ((klein_triangle_hull_iff _ _ _ _ hPos).mp hx.2).1
  have hpH := interior_orient_pos (H k) (H (k + 1)) p hHNe (interior_mono hSub hpB)
  rw [←h₀,←h₁,orient_reverse] at hpH
  have hpSign : orient (I r) (I (r + 1)) (K p) < 0 :=
    (hSigns p hpD).2.mpr (neg_pos.mp hpH)
  let U := ball (K q) ε ∩ (ball (0 : ℂ) 1 ∩ {x | orient (I r) (I (r + 1)) x < 0})
  have hOrient : Continuous (fun x => orient (I r) (I (r + 1)) x) := by
    unfold orient cross
    fun_prop
  have hOpen : IsOpen U :=
    isOpen_ball.inter (isOpen_ball.inter (isOpen_lt hOrient continuous_const))
  have hV : U ⊆ finiteOriginKleinAtlasTile s S C := by
    intro x hx
    exact (hεNear x hx.1 hx.2.1).2.mpr hx.2.2.le
  exact ⟨p,hpB,interior_maximal hV hOpen ⟨hηNear hpη,kleinAction_mem_ball g hpD,hpSign⟩⟩

end WP.V5.Brownian.BC
