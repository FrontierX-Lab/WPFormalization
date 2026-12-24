import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedCornerOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeOrder

/-! The increasing horizontal development reads the opposite local turn
to the old forward DFS convention at the first actual cubic vertex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot OpeningHead FirstCut HeadBlob
open WP.V5.Local WP.V5.Local.Representation

/-- A true ordinary edge has different dual endpoints. The two planes
agree at a positive decorated shared corner but bend strictly across
the actual seam. Their positive support centers cannot coincide. -/
theorem actual_finite_ordinary_seam_dual_centers_ne (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    finiteOriginKleinDualCenter t R (v,d) ≠ finiteOriginKleinDualCenter t R (w,d) := by
  let P := finiteOriginKleinAtlasPlane t R (v,d)
  let Q := finiteOriginKleinAtlasPlane t R (w,d)
  let p := finiteOriginKleinDualCenter t R (v,d)
  let q := finiteOriginKleinDualCenter t R (w,d)
  let G := finiteOriginKleinTileCorner t R (v,d)
  let H := finiteOriginKleinTileCorner t R (w,d)
  let W := finiteOriginKleinWeight t R
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j k hSide
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (d:SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have h₀ : G j = H (k+1) := hSeam.1
  have hPV : P (G j) = W (G j) := finiteOriginKleinTilePlane_eval t R _ j
  have hQV : Q (H (k+1)) = W (H (k+1)) := finiteOriginKleinTilePlane_eval t R _ (k+1)
  have hEq : P (G j) = Q (G j) := by rw [hPV,h₀,hQV]
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (e : R.cusps.lift.group) := C⁻¹*((e⁻¹:R.cusps.lift.group):SL(2,ℝ))
  obtain ⟨a,b,ha,_,_⟩ := actual_finite_ordinary_seam_origin_sites t R hN v w j k hSide d
  have ha' : originKleinPole (M a) = G j := ha
  have hDec : 0 < P (G j) := by
    rw [hPV,←ha',show W (originKleinPole (M a)) = _ from finiteOriginKleinWeight_at_site t R a]
    exact originKleinDecoration_pos _
  have hP := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.1
  have hQ := (actual_finite_atlas_plane_eq_dual_support t R (w,d)).2.1
  have hP' (r : ℂ) : P r = kleinPhysicalSupport p (P 0) r := congrFun hP r
  have hQ' (r : ℂ) : Q r = kleinPhysicalSupport q (Q 0) r := congrFun hQ r
  intro hPQ
  change p = q at hPQ
  have hFactor : 1-(p*star (G j)).re ≠ 0 := by
    intro he
    rw [hP',kleinPhysicalSupport,he,mul_zero] at hDec
    exact (lt_irrefl _) hDec
  rw [hP',hQ',←hPQ] at hEq
  have hScale : P 0 = Q 0 := mul_right_cancel₀ hFactor hEq
  let r := G (j+2)
  have hRank : 0 < orient (G j) (G (j+1)) r := hSeam.2.2.1
  have hEqR : Q r = P r := by rw [hP',hQ',hPQ,hScale]
  exact hRank.not_ge ((actual_finiteAtlas_ordinary_klein_side_order t R hN v w j k hSide d r).2.mp hEqR.le)

private theorem original_right_side_is_true_child {c : Code} {v w : Vertex c} {k : Fin 3}
    (hSide : AdjacentSides c v 2 w k) : w.val = v.val.map (· ++ [true]) := by
  obtain ⟨_,p,hp,h | ⟨q,b,hp',hv,hSide⟩⟩ := hSide
  · have h : (2:Fin 3) = 0 := h.2.2
    omega
  · rw [hp,hv,hp']
    cases b
    · simp at hSide
    · rfl

private theorem literal_old_visit_list_starts_left (t : FiniteTree) (hN : 2 ≤ t.1.numLeaves) :
    (finiteContourEdgeVisits t)[1]? = some ([false],true) ∧
      (finiteContourOppositeVisits t)[1]? = some ([true],true) := by
  have hL : (decode t.1 t.2).numLeaves = t.1.numLeaves := by
    rw [native_decode_legacy,WP.V5.BC.decode_numLeaves]
  rw [finiteContourEdgeVisits,finiteContourOppositeVisits]
  cases hT : decode t.1 t.2 with
  | nil =>
    rw [hT] at hL
    change 1 = t.1.numLeaves at hL
    omega
  | node ab L R =>
    cases L <;> cases R <;> simp [contourEdgeVisits,contourOppositeVisits]

/-- The old readout takes the false child first. At its actual first
cubic, the root development in increasing horizontal order takes the
original true child after the incoming side. This verifies the convention
difference on real points of the same original finite quotient. -/
theorem actual_old_root_first_red_turn_and_visit_order (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let v := oldOpeningAdjacentVertex t.val
    (finiteContourEdgeVisits t.val)[1]? = some ([false],true) ∧
    (finiteContourOppositeVisits t.val)[1]? = some ([true],true) ∧
    ∃ (w : Vertex (.inl t.val)) (k : Fin 3) (δ : Δ) (y z : ℍ),
      w.val = some [true] ∧ AdjacentSides (.inl t.val) v 2 w k ∧
      finiteOriginKleinDualCenter t R (v,1) = klein y ∧
      klein z ∈ segment ℝ (klein y) (finiteOriginKleinDualCenter t R (w,1)) ∧
      let S := P⁻¹*(δ:SL(2,ℝ))
      S • y ∈ frontier (originHeightCell Δ P) ∧
        S • z ∈ frontier (originHeightCell Δ P) ∧ (S • y).re < (S • z).re := by
  intro Δ P v
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  have hv : vertexAngles (.inl t.val) v = some (openingHeadAngles t.val) :=
    old_opening_adjacent_vertex_angles t.val hN
  obtain ⟨w,k,hAdj⟩ : ∃ w k, AdjacentSides (.inl t.val) v 2 w k := by
    rcases actual_finiteAtlas_side_incidence t.val v 2 with ⟨w,k,h⟩ | ⟨w,k,h⟩ | ⟨h,_⟩
    · exact ⟨w,k,h⟩
    · have hz : (2:Fin 3) = 0 := h.1
      omega
    · have he : vertexAngles (.inl t.val) v = none := h
      simp [hv] at he
  have hw : w.val = some [true] := original_right_side_is_true_child hAdj
  obtain ⟨y,a,δ,hy,ha,hI,hRed,hTurn⟩ :=
    actual_finite_cubic_corner_two_red_sides_in_order t R hN v (openingHeadAngles t.val) hv 1 0
  let S := P⁻¹*(δ:SL(2,ℝ))
  let A := finiteOriginKleinDualCenter t R (v,1)
  let B := finiteOriginKleinDualCenter t R (w,1)
  let p := (1/2:ℝ) • A+(1/2:ℝ) • B
  have hNe : A ≠ B := actual_finite_ordinary_seam_dual_centers_ne t R hN v w 2 k hAdj 1
  have hA : ‖A‖ < 1 := by
    rw [show A = klein y from hy]
    exact klein_norm_lt_one y
  have hB : ‖B‖ ≤ 1 := by
    have he := (actual_finite_atlas_plane_eq_dual_support t R (w,1)).2.2
    cases h : vertexAngles (.inl t.val) w with
    | none =>
      simp only [h] at he
      rw [show B = _ from he]
      exact (finiteOriginKleinTileCorner_norm t R (w,1) 2).le
    | some ab =>
      simp only [h] at he
      obtain ⟨z,_,_,hz⟩ := he
      rw [show B = _ from hz]
      exact (klein_norm_lt_one _).le
  have hP : p ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [hA,hB]
  let z := kleinHomeomorph.symm ⟨p,hP⟩
  have hz : klein z = p := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨p,hP⟩)
  have hZ : klein z ∈ segment ℝ A B := ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,hz.symm⟩
  have hNe' : z ≠ y := by
    intro he
    rw [he,←hy] at hz
    apply hNe
    apply Complex.ext
    · have he := congrArg Complex.re hz
      simp only [p,Complex.add_re,Complex.smul_re,smul_eq_mul] at he
      linarith only [he]
    · have he := congrArg Complex.im hz
      simp only [p,Complex.add_im,Complex.smul_im,smul_eq_mul] at he
      linarith only [he]
  obtain ⟨hZRed,hZLe⟩ := (hTurn w k z hZ).2 (.inl hAdj)
  have hOld := literal_old_visit_list_starts_left t.val hN
  refine ⟨hOld.1,hOld.2,w,k,δ,y,z,hw,hAdj,hy,?_,hRed,hZRed,lt_of_le_of_ne hZLe ?_⟩
  · rw [←hy]
    exact hZ
  · intro he
    obtain ⟨g,hg,hForm⟩ := finiteOriginUnitFrame_primitive t R
    rw [frontier_originHeightCell_eq_red_graph Δ P g hg hForm] at hRed hZRed
    apply hNe'
    apply MulAction.injective S
    exact UpperHalfPlane.ext (Complex.ext he.symm (hZRed.trans
      ((congrArg (originRedHeight Δ P) he.symm).trans hRed.symm)))

end WP.V5.Brownian.BC
