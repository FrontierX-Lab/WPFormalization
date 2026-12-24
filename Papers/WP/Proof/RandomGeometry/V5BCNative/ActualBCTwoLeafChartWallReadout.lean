import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCDevelopedSideLines
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningDevelopedRegions

/-! Pull the actual four crossed child walls and both missed root walls
back to the same original cubic chart. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Local WP.V5.Brownian.BC.Geometry SideDevelopment OpeningHead
open WP.Geometry.HyperbolicModel.Axial.Classification

/-- A literal triangle side expressed in the chosen chart of the
original developed atlas. -/
def bcRelativeChartWall {c : Code} (D : DevelopingAtlas c) (v w : Vertex c) (k : Fin 3) : Set ℍ :=
  range (fun t => ((D.chart v)⁻¹ * D.chart w) • sidePoint k t)

private theorem bc_cubic_child_centres (L : LambdaTriple) (h : L 0 = 1)
    (hx : 0 < L 1) (hy : 0 < L 2) :
    sideCentre L 1 = Real.log (L 2) ∧ sideCentre L 2 = -Real.log (L 1) := by
  have hR : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  constructor
  · simp only [sideCentre,show (1 : Fin 3) ≠ 0 by decide,ite_false,ite_true,horocycleData,h,
      one_mul,mul_one]
    rw [Real.log_div (mul_ne_zero hR.ne' hy.ne') hx.ne',
      Real.log_mul hR.ne' hy.ne',Real.log_div (mul_ne_zero hx.ne' hy.ne') hR.ne',
      Real.log_mul hx.ne' hy.ne']
    ring
  · simp only [sideCentre,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
      ite_false,horocycleData,h,one_mul,mul_one]
    rw [Real.log_div (mul_ne_zero hx.ne' hy.ne') hR.ne',Real.log_mul hx.ne' hy.ne',
      Real.log_div (mul_ne_zero hR.ne' hx.ne') hy.ne',Real.log_mul hR.ne' hx.ne']
    ring

private theorem bc_relative_side_is_chart_step {c : Code} (D : DevelopingAtlas c)
    (v w : Vertex c) (j k : Fin 3) (h : AdjacentSides c v j w k) :
    (D.chart v)⁻¹ * D.chart w =
      developingStep j k (vertexCentre c v j + vertexCentre c w k) := by
  rw [chart_step D v w j k h]
  group

/-- The four wall equations are those of the original fold sides in the
same cubic chart used to compute traces and physical axes. -/
theorem actual_bc_two_leaf_child_wall_readout (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell)
    (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    bcRelativeChartWall D v vL 1 = bcSemicircle 1 (y+1) ∧
      bcRelativeChartWall D v vL 2 = bcVertical (y+1) ∧
      bcRelativeChartWall D v vR 1 = bcVertical (-x) ∧
      bcRelativeChartWall D v vR 2 = bcSemicircle (-x) 0 := by
  intro t v vL vR x y
  obtain ⟨h₀,h₁,h₂⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₂]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  obtain ⟨hCL,hCR⟩ := bc_cubic_child_centres _ h₀ hx hy
  have hAdjacentL : AdjacentSides (.inl t) v 1 vL 0 :=
    ⟨rfl,[false],rfl,Or.inr ⟨[],false,rfl,rfl,rfl⟩⟩
  have hAdjacentR : AdjacentSides (.inl t) v 2 vR 0 :=
    ⟨rfl,[true],rfl,Or.inr ⟨[],true,rfl,rfl,rfl⟩⟩
  have hL := bc_relative_side_is_chart_step D _ _ _ _ hAdjacentL
  have hR := bc_relative_side_is_chart_step D _ _ _ _ hAdjacentR
  have hL₀ : vertexCentre (.inl t) vL 0 = 0 := rfl
  have hR₀ : vertexCentre (.inl t) vR 0 = 0 := rfl
  change vertexCentre (.inl t) v 1 = Real.log y at hCL
  change vertexCentre (.inl t) v 2 = -Real.log x at hCR
  rw [hCL,hL₀,add_zero] at hL
  rw [hCR,hR₀,add_zero] at hR
  unfold bcRelativeChartWall
  rw [hL,hR]
  exact ⟨(bc_left_fold_developed_wall_ranges y hy).1,(bc_left_fold_developed_wall_ranges y hy).2,
    (bc_right_fold_developed_wall_ranges x hx).1,(bc_right_fold_developed_wall_ranges x hx).2⟩

/-- Both original root-leaf fold sides lie strictly on the other side
of the actual root seam in the cubic chart. -/
theorem actual_bc_two_leaf_root_walls_inside_root_exterior (p : ℝ × ℝ)
    (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) (k : Fin 3) (hk : k ≠ 0) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    bcRelativeChartWall D v (rootVertex (.inl t)) k ⊆ developedSideExterior 0 := by
  intro t v
  let r := rootVertex (.inl t)
  have hAdjacent : AdjacentSides (.inl t) r 0 v 0 :=
    ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  have hChart := congrArg Inv.inv (bc_relative_side_is_chart_step D _ _ _ _ hAdjacent)
  rw [mul_inv_rev,inv_inv] at hChart
  rintro z ⟨s,rfl⟩
  change ((D.chart v)⁻¹ * D.chart r) • sidePoint k s ∈ developedSideExterior 0
  rw [hChart]
  apply (developed_step_crosses_exterior 0 0 _ _).mp
  rw [smul_inv_smul,developedInterior_description]
  simp only [ite_true]
  fin_cases k
  · exact (hk rfl).elim
  · norm_num [sidePoint]
    positivity
  · norm_num [sidePoint]
    positivity

set_option maxHeartbeats 400000 in
-- The chart aliases contain the dependent proofs of the two child addresses.
set_option backward.isDefEq.respectTransparency false in
/-- Each of the two physical axes avoids the original root fold walls,
and hits the stated original child walls exactly once. -/
theorem actual_bc_two_leaf_chart_wall_crossings (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let x := vertexLambdas (.inl t) v 1
    let y := vertexLambdas (.inl t) v 2
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    ∀ (hAB : 2 < |Matrix.trace (A*B : SL(2, ℝ)).val|)
      (hBA : 2 < |Matrix.trace (B*A : SL(2, ℝ)).val|),
    let I := range (hyperbolicAxis (A*B) hAB)
    let O := range (hyperbolicAxis (B*A) hBA)
    (∃! z, z ∈ I ∩ bcRelativeChartWall D v vR 2) ∧
      (∃! z, z ∈ I ∩ bcRelativeChartWall D v vL 1) ∧
      (∃! z, z ∈ O ∩ bcRelativeChartWall D v vR 1) ∧
      (∃! z, z ∈ O ∩ bcRelativeChartWall D v vL 2) ∧
      (∀ k ≠ 0, Disjoint (I ∪ O) (bcRelativeChartWall D v (rootVertex (.inl t)) k)) := by
  intro t v vL vR x y A B hAB hBA I O
  obtain ⟨hL₁,hL₂,hR₁,hR₂⟩ := actual_bc_two_leaf_child_wall_readout p hp D
  obtain ⟨_,h₀,h₁⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₀]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  obtain ⟨hIs,hIt,hOs,hOt,hNo⟩ := bc_actual_two_leaf_axis_wall_intersections x y hx hy hAB hBA
  change bcRelativeChartWall D v vL 1 = bcSemicircle 1 (y+1) at hL₁
  change bcRelativeChartWall D v vL 2 = bcVertical (y+1) at hL₂
  change bcRelativeChartWall D v vR 1 = bcVertical (-x) at hR₁
  change bcRelativeChartWall D v vR 2 = bcSemicircle (-x) 0 at hR₂
  change ∃! z : ℍ, z ∈ I ∩ bcSemicircle (-x) 0 at hIs
  change ∃! z : ℍ, z ∈ I ∩ bcSemicircle 1 (y+1) at hIt
  change ∃! z : ℍ, z ∈ O ∩ bcVertical (-x) at hOs
  change ∃! z : ℍ, z ∈ O ∩ bcVertical (y+1) at hOt
  change ∀ z ∈ I ∪ O, z.re < z.re^2 + z.im^2 at hNo
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hR₂]
    exact hIs
  · rw [hL₁]
    exact hIt
  · rw [hR₁]
    exact hOs
  · rw [hL₂]
    exact hOt
  · intro k hk
    apply disjoint_left.mpr
    intro z hz hRoot
    have hE := actual_bc_two_leaf_root_walls_inside_root_exterior p D k hk hRoot
    exact (not_lt_of_ge (hNo z hz).le) ((old_root_exterior_mem_iff z).mp hE)

end WP.V5.Brownian.BC.FiniteForestGeometry
