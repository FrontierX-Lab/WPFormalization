import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinTiles

/-! Genuine local half-neighborhoods of the closed tiles in the open
Klein disk of the actual finite or infinite graft. -/
noncomputable section
open Set Metric Filter
open scoped Topology MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

abbrev graftKleinAtlasCorner (g : GraftedData) (a : GraftAtlasTileIndex g) :=
  graftKleinCorner (graftKleinChart g a)

theorem graftKleinAtlasCorner_orient_pos (g : GraftedData) (a : GraftAtlasTileIndex g) (j : Fin 3) :
    let G := graftKleinAtlasCorner g a
    0 < orient (G j) (G (j+1)) (G (j+2)) := by
  intro G
  let B := graftKleinChart g a
  let A := Matrix.SpecialLinearGroup.mapGL ℝ B
  let p := triangleKleinCorner
  have hN (i : Fin 3) := (triangleKleinCorner_norm i).le
  have h := (kleinAction_orient_sign_closed A (p j) (p (j+1)) (p (j+2))
    (hN _) (hN _) (hN _)).1
  have hD : A.val.det = 1 := B.det_coe
  rw [hD,one_pow,one_mul] at h
  apply h.mpr
  fin_cases j <;> norm_num [p,triangleKleinCorner,orient,cross,Fin.add_def]

theorem graftKleinAtlasCorner_norm (g : GraftedData) (a : GraftAtlasTileIndex g) (j : Fin 3) :
    ‖graftKleinAtlasCorner g a j‖ = 1 := by
  let B := graftKleinChart g a
  let P := B*triangleCornerSL j
  have hI : Complex.I ∈ Metric.closedBall (0 : ℂ) 1 := by norm_num [Metric.mem_closedBall,dist_eq_norm]
  change ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner j)‖ = 1
  rw [←triangleCornerSL_klein_I,←slKleinAction_mul_closed _ _ hI]
  change ‖kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I‖ = 1
  have h := originKleinPole_eq_actual_ideal_point P⁻¹
  rw [inv_inv] at h
  rw [←h,originKleinPole_norm]

theorem graftKleinAtlasTile_eq_three_corners (g : GraftedData) (a : GraftAtlasTileIndex g) (j : Fin 3) :
    let G := graftKleinAtlasCorner g a
    graftKleinAtlasTile g a =
      ball (0 : ℂ) 1 ∩ convexHull ℝ ({G j,G (j+1),G (j+2)}:Set ℂ) := by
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
theorem graftKleinAtlasTile_mem_interior_of_signs (g : GraftedData) (a : GraftAtlasTileIndex g)
    (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1)
    (hSigns : ∀ j : Fin 3, 0 < orient (graftKleinAtlasCorner g a j)
      (graftKleinAtlasCorner g a (j+1)) q) :
    q ∈ interior (graftKleinAtlasTile g a) := by
  let G := graftKleinAtlasCorner g a
  let U := ((ball (0 : ℂ) 1 ∩ {p | 0 < orient (G 0) (G 1) p}) ∩
    {p | 0 < orient (G 1) (G 2) p}) ∩ {p | 0 < orient (G 2) (G 0) p}
  have hU : IsOpen U :=
    ((isOpen_ball.inter (orient_pos_open _ _)).inter (orient_pos_open _ _)).inter
      (orient_pos_open _ _)
  have hA : 0 < orient (G 0) (G 1) (G 2) := graftKleinAtlasCorner_orient_pos g a 0
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds ?_) ?_)
  · exact ⟨⟨⟨hq,hSigns 0⟩,hSigns 1⟩,hSigns 2⟩
  · rintro p ⟨⟨⟨hpD,hp01⟩,hp12⟩,hp20⟩
    rw [graftKleinAtlasTile_eq_three_corners g a 0]
    exact ⟨hpD,(klein_triangle_hull_iff (G 0) (G 1) (G 2) p hA).mpr
      ⟨hp01.le,hp12.le,hp20.le⟩⟩

/-- Every true point of a tile is interior or a point of a true complete
geodesic side of that tile. -/
theorem graftKleinAtlasTile_interior_or_side (g : GraftedData) (a : GraftAtlasTileIndex g) {q : ℂ}
    (hq : q ∈ graftKleinAtlasTile g a) :
    let G := graftKleinAtlasCorner g a
    q ∈ interior (graftKleinAtlasTile g a) ∨
      ∃ j : Fin 3, orient (G j) (G (j+1)) q = 0 := by
  intro G
  by_cases h : ∃ j : Fin 3, orient (G j) (G (j+1)) q = 0
  · exact Or.inr h
  · apply Or.inl
    apply graftKleinAtlasTile_mem_interior_of_signs g a q hq.1
    intro j
    have hP := hq
    rw [graftKleinAtlasTile_eq_three_corners g a j] at hP
    have hn := ((klein_triangle_hull_iff _ _ _ q
      (graftKleinAtlasCorner_orient_pos g a j)).mp hP.2).1
    exact lt_of_le_of_ne hn (fun he => h ⟨j,he.symm⟩)

/-- At a finite relative point of the actual side, the true two neighboring
hulls give both sides of the closed local split. -/
theorem graftKleinAtlasTile_side_neighborhood (g : GraftedData) (a b : GraftAtlasTileIndex g) (j k : Fin 3)
    (h₀ : graftKleinAtlasCorner g a j = graftKleinAtlasCorner g b (k+1))
    (h₁ : graftKleinAtlasCorner g a (j+1) = graftKleinAtlasCorner g b k)
    {q : ℂ} (hq : q ∈ graftKleinAtlasTile g a)
    (hSide : orient (graftKleinAtlasCorner g a j)
      (graftKleinAtlasCorner g a (j+1)) q = 0) :
    let G := graftKleinAtlasCorner g a
    ∃ ε > 0, ∀ p ∈ ball q ε, p ∈ ball (0 : ℂ) 1 →
      (p ∈ graftKleinAtlasTile g a ↔ 0 ≤ orient (G j) (G (j+1)) p) ∧
      (p ∈ graftKleinAtlasTile g b ↔ orient (G j) (G (j+1)) p ≤ 0) := by
  intro G
  let H := graftKleinAtlasCorner g b
  have ha := graftKleinAtlasCorner_orient_pos g a j
  have hb := graftKleinAtlasCorner_orient_pos g b k
  change G j = H (k+1) at h₀
  change G (j+1) = H k at h₁
  change 0 < orient (H k) (H (k+1)) (H (k+2)) at hb
  rw [←h₀,←h₁] at hb
  have hT := hq
  rw [graftKleinAtlasTile_eq_three_corners g a j] at hT
  have hqN : ‖q‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hT.1
  obtain ⟨ε,hε,hLocal⟩ := klein_triangle_pair_covers_near (G j) (G (j+1)) (G (j+2))
    (H (k+2)) q ha hb (graftKleinAtlasCorner_norm g a j)
    (graftKleinAtlasCorner_norm g a (j+1)) hqN hT.2 hSide
  refine ⟨ε,hε,fun p hp hpD => ?_⟩
  rw [graftKleinAtlasTile_eq_three_corners g a j,
    graftKleinAtlasTile_eq_three_corners g b k]
  change (p ∈ ball (0 : ℂ) 1 ∩ convexHull ℝ ({G j,G (j+1),G (j+2)}:Set ℂ) ↔ _) ∧
    (p ∈ ball (0 : ℂ) 1 ∩ convexHull ℝ ({H k,H (k+1),H (k+2)}:Set ℂ) ↔ _)
  rw [←h₀,←h₁]
  simpa only [Set.mem_inter_iff,hpD,true_and] using hLocal p hp

end WP.V5.Brownian.BC.GraftDeterministic
