import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCSemicircleClipping

/-! Take exactly the two primitive-axis fragments between their original
fold contacts, in the chamber of the actual finite BC realization. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane unitInterval Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry OpeningHead VertexRoot
open WP.V5.Local WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

private theorem bc_relative_wall_point_in_chamber (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (j : Fin 3) {z : ℍ}
    (h : z ∈ bcRelativeChartWall R.geometry.atlas v w j) :
    R.geometry.atlas.chart v • z ∈ bcFiniteDevelopedClosedTiles t R := by
  obtain ⟨s,rfl⟩ := h
  change R.geometry.atlas.chart v •
    (((R.geometry.atlas.chart v)⁻¹ * R.geometry.atlas.chart w) • sidePoint j s) ∈ _
  rw [mul_smul,smul_inv_smul]
  exact mem_iUnion.mpr ⟨w,sidePoint j s,sidePoint_mem j s,rfl⟩

private theorem bc_actual_cubic_fold_avoidance (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t : StrictFiniteTree 0 := ⟨actualBCTwoLeafTree p,(actual_bc_two_leaf_strict_iff p).mpr hp⟩
    let D := R.geometry.atlas
    let v := addressVertex (.inl t.val) [] (by rfl)
    let vL := addressVertex (.inl t.val) [false] (by rfl)
    let vR := addressVertex (.inl t.val) [true] (by rfl)
    ∀ (z : ℍ),
      (∀ j ≠ 0, z ∉ bcRelativeChartWall D v (rootVertex (.inl t.val)) j) →
      (∀ j ≠ 0, z ∉ bcRelativeChartWall D v vL j) →
      (∀ j ≠ 0, z ∉ bcRelativeChartWall D v vR j) →
      D.chart v • z ∉ bcFiniteDevelopedFolds t R := by
  intro t D v vL vR z h₀ hL hR hFold
  obtain ⟨a,s,j,hj,hA⟩ := hFold
  have hz : z ∈ bcRelativeChartWall D v a.val j := by
    refine ⟨s,?_⟩
    change ((D.chart v)⁻¹ * D.chart a.val) • sidePoint j s = z
    rw [mul_smul,←hA,inv_smul_smul]
  rcases actual_bc_two_leaf_fold_index_cases p a with ha | ha | ha
  · exact h₀ j hj (ha ▸ hz)
  · change a.val = vL at ha
    exact hL j hj (ha ▸ hz)
  · change a.val = vR at ha
    exact hR j hj (ha ▸ hz)

private theorem bc_actual_cubic_zero_real_interior (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t : StrictFiniteTree 0 := ⟨actualBCTwoLeafTree p,(actual_bc_two_leaf_strict_iff p).mpr hp⟩
    let v := addressVertex (.inl t.val) [] (by rfl)
    ∀ z : ℍ, z.re = 0 →
      R.geometry.atlas.chart v • z ∈ interior (bcFiniteDevelopedClosedTiles t R) := by
  intro t v z hz
  let vR := addressVertex (.inl t.val) [true] (by rfl)
  have hAdj : AdjacentSides (.inl t.val) v 2 vR 0 :=
    ⟨rfl,[true],rfl,Or.inr ⟨[],true,rfl,rfl,rfl⟩⟩
  have hSide : sidePoint 2 (-Real.log z.im) = z := by
    apply UpperHalfPlane.ext_re_im
    · simpa only [sidePoint,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
        ite_false,UpperHalfPlane.re] using hz.symm
    · change Real.exp (-(-Real.log z.im)) = z.im
      rw [neg_neg,Real.exp_log z.im_pos]
  rw [← hSide]
  exact actual_bc_finite_paired_seam_interior t R v vR 2 0 (Or.inl hAdj) (-Real.log z.im)

private theorem bc_arc_meets_zero_real {z w : ℍ} (F : Path z w) (hz : z.re < 0)
    (hw : 0 < w.re) (hF : ∀ s : unitInterval, (F s).re = z.re+(w.re-z.re)*(s:ℝ)) :
    ∃ s ∈ Ioo (0 : unitInterval) 1, (F s).re = 0 := by
  have hZW : 0 < w.re-z.re := by linarith
  let a := -z.re/(w.re-z.re)
  have h₀ : 0 < a := div_pos (neg_pos.mpr hz) hZW
  have h₁ : a < 1 := (div_lt_one₀ hZW).mpr (by linarith)
  let s : unitInterval := ⟨a,h₀.le,h₁.le⟩
  refine ⟨s,⟨h₀,h₁⟩,?_⟩
  rw [hF]
  change z.re+(w.re-z.re)*(-z.re/(w.re-z.re)) = 0
  field_simp [hZW.ne']
  ring

/-- One actual clipped lift of a physical axis, with its two endpoints
in the original chamber and its interior away from the folded sides. -/
structure BCClippedAxisArc (C W L : Set ℍ) (z w : ℍ) where
  path : Path z w
  injective : Function.Injective path
  axis : ∀ s, path s ∈ L
  chamber : ∀ s, path s ∈ C
  no_fold : ∀ s ∈ Ioo (0 : unitInterval) 1, path s ∉ W

set_option maxHeartbeats 1000000 in
-- The exact arc types contain the dependent vertex addresses and their four fold contacts.
set_option backward.isDefEq.respectTransparency false in
/-- Both original axes supply embedded clipped paths, with precisely the
two endpoint identifications furnished by their actual child generators. -/
theorem actual_bc_two_leaf_clipped_axis_arcs (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (R : FiniteRealization (actualBCTwoLeafTree p)) :
    let t : StrictFiniteTree 0 := ⟨actualBCTwoLeafTree p,(actual_bc_two_leaf_strict_iff p).mpr hp⟩
    let D := R.geometry.atlas
    let v := addressVertex (.inl t.val) [] (by rfl)
    let vL := addressVertex (.inl t.val) [false] (by rfl)
    let vR := addressVertex (.inl t.val) [true] (by rfl)
    let x := vertexLambdas (.inl t.val) v 1
    let y := vertexLambdas (.inl t.val) v 2
    let A := bcChildFoldSL 1 (Real.log y)
    let B := bcChildFoldSL 2 (-Real.log x)
    ∀ (hAB : 2 < |Matrix.trace (A*B : SL(2, ℝ)).val|)
      (hBA : 2 < |Matrix.trace (B*A : SL(2, ℝ)).val|),
    let innerAxis := range (hyperbolicAxis (A*B) hAB)
    let outerAxis := range (hyperbolicAxis (B*A) hBA)
    let C := (fun z : ℍ => D.chart v • z) ⁻¹' bcFiniteDevelopedClosedTiles t R
    let W := (fun z : ℍ => D.chart v • z) ⁻¹' bcFiniteDevelopedFolds t R
    ∃ zR ∈ innerAxis ∩ bcRelativeChartWall D v vR 2,
      ∃ zL ∈ innerAxis ∩ bcRelativeChartWall D v vL 1,
        ∃ wR ∈ outerAxis ∩ bcRelativeChartWall D v vR 1,
          ∃ wL ∈ outerAxis ∩ bcRelativeChartWall D v vL 2,
        wR = B • zR ∧ wL = A⁻¹ • zL ∧
        Nonempty (BCClippedAxisArc C W innerAxis zR zL) ∧
        Nonempty (BCClippedAxisArc C W outerAxis wR wL) := by
  intro t D v vL vR x y A B hAB hBA innerAxis outerAxis C W
  have hWalls := actual_bc_two_leaf_chart_wall_crossings p hp D hAB hBA
  change (∃! z : ℍ, z ∈ innerAxis ∩ bcRelativeChartWall D v vR 2) ∧
    (∃! z : ℍ, z ∈ innerAxis ∩ bcRelativeChartWall D v vL 1) ∧
    (∃! z : ℍ, z ∈ outerAxis ∩ bcRelativeChartWall D v vR 1) ∧
    (∃! z : ℍ, z ∈ outerAxis ∩ bcRelativeChartWall D v vL 2) ∧
    (∀ j ≠ 0, Disjoint (innerAxis ∪ outerAxis)
      (bcRelativeChartWall D v (rootVertex (.inl t.val)) j)) at hWalls
  obtain ⟨⟨zR,hzR,hU₁⟩,⟨zL,hzL,hU₂⟩,⟨wR,hwR,hU₃⟩,⟨wL,hwL,hU₄⟩,hRoot⟩ := hWalls
  obtain ⟨hPairL,hPairR⟩ := actual_bc_two_leaf_axis_crossing_pairs p hp D hAB hBA
  have hPR : wR = B • zR := (hU₃ _ (hPairR hzR)).symm
  have hPL : wL = A⁻¹ • zL := (hU₄ _ (hPairL hzL)).symm
  have hForms := actual_bc_two_leaf_child_wall_readout p hp D
  change bcRelativeChartWall D v vL 1 = bcSemicircle 1 (y+1) ∧
    bcRelativeChartWall D v vL 2 = bcVertical (y+1) ∧
    bcRelativeChartWall D v vR 1 = bcVertical (-x) ∧
    bcRelativeChartWall D v vR 2 = bcSemicircle (-x) 0 at hForms
  obtain ⟨hL₁,hL₂,hR₁,hR₂⟩ := hForms
  obtain ⟨_,h₀,h₁⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t.val) v 1
    rw [h₀]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t.val) v 2
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  have hzR₀ : zR.re < 0 :=
    (bc_semicircle_real_extent (show -x < 0 by linarith) (hR₂ ▸ hzR.2)).2
  have hzL₀ : 0 < zL.re :=
    lt_trans zero_lt_one (bc_semicircle_real_extent (show 1 < y+1 by linarith) (hL₁ ▸ hzL.2)).1
  have hwR₀ : wR.re < 0 := by
    have hwRprop := hR₁ ▸ hwR.2
    change wR.re = -x at hwRprop
    linarith
  have hwL₀ : 0 < wL.re := by
    have hwLprop := hL₂ ▸ hwL.2
    change wL.re = y+1 at hwLprop
    linarith
  have hMake (L : Set ℍ) (a b : ℝ) (hab : a < b) (hL : L = bcSemicircle a b)
      (r l : ℍ) (hr : r ∈ L) (hl : l ∈ L) (hr₀ : r.re < 0) (hl₀ : 0 < l.re)
      (hrC : r ∈ C) (hlC : l ∈ C)
      (hAway : ∀ z ∈ L, z ≠ r → z ≠ l → z ∉ W) :
      Nonempty (BCClippedAxisArc C W L r l) := by
    obtain ⟨F,hF,hFL,hRe⟩ := bc_semicircle_embedded_arc hab (hL ▸ hr) (hL ▸ hl) (hr₀.trans hl₀)
    have hFaxis (s) : F s ∈ L := hL.symm ▸ hFL ⟨s,rfl⟩
    have hFn (s) (hs : s ∈ Ioo (0 : unitInterval) 1) : F s ∉ W := by
      apply hAway _ (hFaxis s)
      · exact fun he => hs.1.ne' (hF (he.trans F.source.symm))
      · exact fun he => hs.2.ne (hF (he.trans F.target.symm))
    have hIn : ∃ s ∈ Ioo (0 : unitInterval) 1, D.chart v • F s ∈
        interior (bcFiniteDevelopedClosedTiles t R) := by
      obtain ⟨s,hs,hZ⟩ := bc_arc_meets_zero_real F hr₀ hl₀ hRe
      exact ⟨s,hs,bc_actual_cubic_zero_real_interior p hp R (F s) hZ⟩
    exact ⟨⟨F,hF,hFaxis,
      actual_bc_finite_clip_path_to_chamber t R v F hrC hlC hIn hFn,hFn⟩⟩
  have hUnused := bc_actual_two_leaf_unused_child_walls_disjoint x y hx hy hAB hBA
  change Disjoint innerAxis (bcVertical (-x)∪bcVertical (y+1)) ∧
    Disjoint outerAxis (bcSemicircle (-x) 0∪bcSemicircle 1 (y+1)) at hUnused
  obtain ⟨u,hu,v',hv,hU,hV⟩ := bc_child_fold_product_fixed_endpoints x y hx hy
  obtain ⟨u',hu',v'',hv',hU',hV'⟩ := bc_swapped_child_fold_product_fixed_endpoints x y hx hy
  have huv : u < v' := by linarith [hu.2,hv.1]
  have huv' : u' < v'' := by linarith
  have hI : innerAxis = bcSemicircle u v' :=
    bc_hyperbolic_axis_range_of_fixed_endpoints _ hAB u v' huv hU hV
  have hO : outerAxis = bcSemicircle u' v'' :=
    bc_hyperbolic_axis_range_of_fixed_endpoints _ hBA u' v'' huv' hU' hV'
  refine ⟨zR,hzR,zL,hzL,wR,hwR,wL,hwL,hPR,hPL,?_,?_⟩
  · apply hMake innerAxis u v' huv hI zR zL hzR.1 hzL.1 hzR₀ hzL₀
      (bc_relative_wall_point_in_chamber t R _ _ _ hzR.2)
      (bc_relative_wall_point_in_chamber t R _ _ _ hzL.2)
    intro z hz hnR hnL
    apply bc_actual_cubic_fold_avoidance p hp R z
    · exact fun j hj => disjoint_left.mp (hRoot j hj) (Or.inl hz)
    · intro j hj hWall
      fin_cases j
      · exact (hj rfl).elim
      · exact hnL (hU₂ z ⟨hz,hWall⟩)
      · exact disjoint_left.mp hUnused.1 hz (Or.inr (hL₂ ▸ hWall))
    · intro j hj hWall
      fin_cases j
      · exact (hj rfl).elim
      · exact disjoint_left.mp hUnused.1 hz (Or.inl (hR₁ ▸ hWall))
      · exact hnR (hU₁ z ⟨hz,hWall⟩)
  · apply hMake outerAxis u' v'' huv' hO wR wL hwR.1 hwL.1 hwR₀ hwL₀
      (bc_relative_wall_point_in_chamber t R _ _ _ hwR.2)
      (bc_relative_wall_point_in_chamber t R _ _ _ hwL.2)
    intro z hz hnR hnL
    apply bc_actual_cubic_fold_avoidance p hp R z
    · exact fun j hj => disjoint_left.mp (hRoot j hj) (Or.inr hz)
    · intro j hj hWall
      fin_cases j
      · exact (hj rfl).elim
      · exact disjoint_left.mp hUnused.2 hz (Or.inr (hL₁ ▸ hWall))
      · exact hnL (hU₄ z ⟨hz,hWall⟩)
    · intro j hj hWall
      fin_cases j
      · exact (hj rfl).elim
      · exact hnR (hU₃ z ⟨hz,hWall⟩)
      · exact disjoint_left.mp hUnused.2 hz (Or.inl (hR₂ ▸ hWall))

end WP.V5.Brownian.BC.FiniteForestGeometry
