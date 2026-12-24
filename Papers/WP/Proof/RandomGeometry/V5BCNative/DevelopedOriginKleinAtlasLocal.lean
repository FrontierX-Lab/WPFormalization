import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasSide

/-! Inside the original disk an atlas point is in a tile interior or in the
relative interior of a genuine shared side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

theorem finiteOriginKleinTileCorner_orient_pos (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    let G := finiteOriginKleinTileCorner t R a
    0 < orient (G j) (G (j+1)) (G (j+2)) := by
  intro G
  let B := (a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1
  let g := Matrix.SpecialLinearGroup.mapGL ℝ B
  let p := triangleKleinCorner
  have hN (i : Fin 3) := (triangleKleinCorner_norm i).le
  have h := (kleinAction_orient_sign_closed g (p j) (p (j+1)) (p (j+2))
    (hN _) (hN _) (hN _)).1
  have hD : g.val.det = 1 := B.det_coe
  rw [hD,one_pow,one_mul] at h
  apply h.mpr
  fin_cases j <;> norm_num [p,triangleKleinCorner,orient,cross,Fin.add_def]

theorem finiteOriginKleinTileCorner_norm (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    ‖finiteOriginKleinTileCorner t R a j‖ = 1 := by
  let B := (a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1
  let P := B*triangleCornerSL j
  have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by norm_num [Metric.mem_closedBall,dist_eq_norm]
  change ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)‖ = 1
  rw [←triangleCornerSL_klein_I,←slKleinAction_mul_closed _ _ hI]
  change ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I‖ = 1
  have h := originKleinPole_eq_actual_ideal_point P⁻¹
  rw [inv_inv] at h
  rw [←h,originKleinPole_norm]

theorem finiteOriginKleinAtlasTile_eq_three_corners (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    let G := finiteOriginKleinTileCorner t R a
    finiteOriginKleinAtlasTile t R a =
      ball (0:ℂ) 1 ∩ convexHull ℝ ({G j,G (j+1),G (j+2)}:Set ℂ) := by
  intro G
  have h : Set.range G = ({G j,G (j+1),G (j+2)}:Set ℂ) := by
    ext q
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases j <;> fin_cases i <;> simp [Fin.add_def]
    · intro hq
      rcases hq with rfl | rfl | rfl <;> exact Set.mem_range_self _
  change ball 0 1 ∩ convexHull ℝ (Set.range G) = _
  rw [h]

private theorem orient_pos_open (a b : ℂ) : IsOpen {q | 0 < orient a b q} := by
  apply isOpen_lt continuous_const
  unfold orient cross
  fun_prop

/-- The exact interior membership when all three signed side inequalities are strict. -/
theorem finiteOriginKleinAtlasTile_mem_interior_of_signs (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group)
    (q : ℂ) (hq : q ∈ ball (0:ℂ) 1)
    (hSigns : ∀ j : Fin 3, 0 < orient (finiteOriginKleinTileCorner t R a j)
      (finiteOriginKleinTileCorner t R a (j+1)) q) :
    q ∈ interior (finiteOriginKleinAtlasTile t R a) := by
  let G := finiteOriginKleinTileCorner t R a
  let U := ((ball (0:ℂ) 1 ∩ {p | 0 < orient (G 0) (G 1) p}) ∩
    {p | 0 < orient (G 1) (G 2) p}) ∩ {p | 0 < orient (G 2) (G 0) p}
  have hU : IsOpen U :=
    ((isOpen_ball.inter (orient_pos_open _ _)).inter (orient_pos_open _ _)).inter
      (orient_pos_open _ _)
  have hA : 0 < orient (G 0) (G 1) (G 2) := finiteOriginKleinTileCorner_orient_pos t R a 0
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds ?_) ?_)
  · exact ⟨⟨⟨hq,hSigns 0⟩,hSigns 1⟩,hSigns 2⟩
  · rintro p ⟨⟨⟨hpD,hp01⟩,hp12⟩,hp20⟩
    rw [finiteOriginKleinAtlasTile_eq_three_corners t R a 0]
    exact ⟨hpD,(klein_triangle_hull_iff (G 0) (G 1) (G 2) p hA).mpr
      ⟨hp01.le,hp12.le,hp20.le⟩⟩

/-- Every true point of a tile is interior or a point of a true complete
geodesic side of that tile. -/
theorem finiteOriginKleinAtlasTile_interior_or_side (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) {q : ℂ}
    (hq : q ∈ finiteOriginKleinAtlasTile t R a) :
    let G := finiteOriginKleinTileCorner t R a
    q ∈ interior (finiteOriginKleinAtlasTile t R a) ∨
      ∃ j : Fin 3, orient (G j) (G (j+1)) q = 0 := by
  intro G
  by_cases h : ∃ j : Fin 3, orient (G j) (G (j+1)) q = 0
  · exact Or.inr h
  · apply Or.inl
    apply finiteOriginKleinAtlasTile_mem_interior_of_signs t R a q hq.1
    intro j
    have hP := hq
    rw [finiteOriginKleinAtlasTile_eq_three_corners t R a j] at hP
    have hn := ((klein_triangle_hull_iff _ _ _ q
      (finiteOriginKleinTileCorner_orient_pos t R a j)).mp hP.2).1
    exact lt_of_le_of_ne hn (fun he => h ⟨j,he.symm⟩)

/-- At a finite relative point of the actual side, the true two neighboring
hulls give both sides of the closed local split. -/
theorem finiteOriginKleinAtlasTile_side_neighborhood (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val)
    (a b : Vertex (.inl t.val) × R.cusps.lift.group) (j k : Fin 3)
    (h₀ : finiteOriginKleinTileCorner t R a j = finiteOriginKleinTileCorner t R b (k+1))
    (h₁ : finiteOriginKleinTileCorner t R a (j+1) = finiteOriginKleinTileCorner t R b k)
    {q : ℂ} (hq : q ∈ finiteOriginKleinAtlasTile t R a)
    (hSide : orient (finiteOriginKleinTileCorner t R a j)
      (finiteOriginKleinTileCorner t R a (j+1)) q = 0) :
    let G := finiteOriginKleinTileCorner t R a
    ∃ ε > 0, ∀ p ∈ ball q ε, p ∈ ball (0:ℂ) 1 →
      (p ∈ finiteOriginKleinAtlasTile t R a ↔ 0 ≤ orient (G j) (G (j+1)) p) ∧
      (p ∈ finiteOriginKleinAtlasTile t R b ↔ orient (G j) (G (j+1)) p ≤ 0) := by
  intro G
  let H := finiteOriginKleinTileCorner t R b
  have ha := finiteOriginKleinTileCorner_orient_pos t R a j
  have hb := finiteOriginKleinTileCorner_orient_pos t R b k
  change G j = H (k+1) at h₀
  change G (j+1) = H k at h₁
  change 0 < orient (H k) (H (k+1)) (H (k+2)) at hb
  rw [←h₀,←h₁] at hb
  have hT := hq
  rw [finiteOriginKleinAtlasTile_eq_three_corners t R a j] at hT
  have hqN : ‖q‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hT.1
  obtain ⟨ε,hε,hLocal⟩ := klein_triangle_pair_covers_near (G j) (G (j+1)) (G (j+2))
    (H (k+2)) q ha hb (finiteOriginKleinTileCorner_norm t R a j)
    (finiteOriginKleinTileCorner_norm t R a (j+1)) hqN hT.2 hSide
  refine ⟨ε,hε,fun p hp hpD => ?_⟩
  rw [finiteOriginKleinAtlasTile_eq_three_corners t R a j,
    finiteOriginKleinAtlasTile_eq_three_corners t R b k]
  change (p ∈ ball (0:ℂ) 1 ∩ convexHull ℝ ({G j,G (j+1),G (j+2)}:Set ℂ) ↔ _) ∧
    (p ∈ ball (0:ℂ) 1 ∩ convexHull ℝ ({H k,H (k+1),H (k+2)}:Set ℂ) ↔ _)
  rw [←h₀,←h₁]
  simpa only [Set.mem_inter_iff,hpD,true_and] using hLocal p hp

/-- The genuine Klein triangle has a nonempty interior, even after restricting
the hull to the original open disk. -/
theorem finiteOriginKleinAtlasTile_interior_nonempty (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) :
    (interior (finiteOriginKleinAtlasTile t R a)).Nonempty := by
  let B := (a.2:SL(2,ℝ))*finiteOriginKleinChart t R a.1
  let g := Matrix.SpecialLinearGroup.mapGL ℝ B
  let p : ℂ := ⟨(1/2:ℝ),0⟩
  have hp : ‖p‖ < 1 := by
    have he : p = ((1/2:ℝ):ℂ) := by apply Complex.ext <;> rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    norm_num
  let q := kleinAction g p
  have hq : q ∈ ball (0:ℂ) 1 := kleinAction_mem_ball g
    (by simpa only [mem_ball,dist_zero_right] using hp)
  refine ⟨q,finiteOriginKleinAtlasTile_mem_interior_of_signs t R a q hq ?_⟩
  intro j
  let P := triangleKleinCorner
  have h₁ : 0 < orient (P j) (P (j+1)) p := by
    fin_cases j <;> norm_num [P,p,triangleKleinCorner,orient,cross,Fin.add_def]
  have he := (kleinAction_orient_sign_closed g _ _ _
    (triangleKleinCorner_norm j).le (triangleKleinCorner_norm (j+1)).le hp.le).1
  have hdet : g.val.det = 1 := B.det_coe
  rw [hdet,one_pow,one_mul] at he
  exact he.mpr h₁

theorem subset_closure_finiteOriginKleinAtlasTile_interior (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) :
    finiteOriginKleinAtlasTile t R a ⊆ closure (interior (finiteOriginKleinAtlasTile t R a)) := by
  rw [(finiteOriginKleinAtlasTile_convex t R a).closure_interior_eq_closure_of_nonempty_interior
    (finiteOriginKleinAtlasTile_interior_nonempty t R a)]
  exact subset_closure

/-- Every ideal vertex of a true atlas tile is a limit of its finite part. -/
theorem finiteOriginKleinTileCorner_mem_closure_tile (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a : Vertex (.inl t.val) × R.cusps.lift.group) (j : Fin 3) :
    finiteOriginKleinTileCorner t R a j ∈ closure (finiteOriginKleinAtlasTile t R a) := by
  let G := finiteOriginKleinTileCorner t R a
  let H := convexHull ℝ (Set.range G)
  have hHull : H ⊆ closedBall (0:ℂ) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro q ⟨i,rfl⟩
    simpa only [mem_closedBall,dist_zero_right] using (finiteOriginKleinTileCorner_norm t R a i).le
  have hIn : interior H ⊆ finiteOriginKleinAtlasTile t R a := by
    intro q hq
    have hBall := interior_mono hHull hq
    rw [interior_closedBall] at hBall
    · exact ⟨hBall,interior_subset hq⟩
    · norm_num
  have hSub : finiteOriginKleinAtlasTile t R a ⊆ H := inter_subset_right
  have hNonempty := (finiteOriginKleinAtlasTile_interior_nonempty t R a).mono (interior_mono hSub)
  apply closure_mono hIn
  rw [(convex_convexHull ℝ (Set.range G)).closure_interior_eq_closure_of_nonempty_interior hNonempty]
  exact subset_closure (subset_convexHull ℝ (Set.range G) (Set.mem_range_self j))


end WP.V5.Brownian.BC
