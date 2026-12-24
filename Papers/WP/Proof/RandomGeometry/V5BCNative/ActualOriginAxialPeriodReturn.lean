import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAxialCrossingItinerary

/-! A complete actual cuff period begins at an original side and ends
at its exact deck-translated copy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.RetainedSides WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginLiftedFanCell S i

/-- The same original tile and side after the actual deck translation. -/
def actualOriginAxialMovedSide (γ : Γ) (s : ActualOriginLiftedDirectedSide S i) :
    ActualOriginLiftedDirectedSide S i := ((s.1.1,γ*s.1.2),s.2)

private theorem actual_origin_axial_moved_corner (γ : Γ) (t : Cell) (k : Fin 3) :
    actualOriginLiftedFanVertex S i (t.1,γ*t.2) k =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ)))
        (actualOriginLiftedFanVertex S i t k) := by
  have hN := (actual_origin_lifted_fan_vertex_geometry S i (t.1,1)).1 k
  rw [actual_origin_lifted_base_vertex_eq] at hN
  have hw : actualOriginQuotientFanVertex S i t.1 k ∈ closedBall (0 : ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using hN.le
  rw [actual_origin_lifted_fan_vertex_eq_deck S i t.1 (γ*t.2) k]
  rw [actual_origin_lifted_fan_vertex_eq_deck S i t.1 t.2 k]
  rw [Subgroup.coe_mul,slKleinAction_mul_closed _ _ hw]

/-- Shifting a crossing by the actual cuff length moves the literal side
by the same deck transformation, with no change of its side index. -/
theorem actual_origin_axial_crossing_deck_period
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (s : ActualOriginLiftedDirectedSide S i) (r : ℝ) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    let L := translationLength (γ : SL(2, ℝ))
    ActualOriginAxialSideCrosses S i B s r ↔
      ActualOriginAxialSideCrosses S i B (actualOriginAxialMovedSide S i γ s) (r+L) := by
  intro B L
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  let K := kleinAction G
  let v := actualOriginLiftedFanVertex S i s.1
  let w := actualOriginLiftedFanVertex S i (s.1.1,γ*s.1.2)
  have hMove (k : Fin 3) : w k = K (v k) := actual_origin_axial_moved_corner S i γ s.1 k
  have hShift : K (klein (B • axis r)) = klein (B • axis (r+L)) := by
    have he := hyperbolicAxis_translates (γ : SL(2, ℝ)) hγ r
    change (γ : SL(2, ℝ)) • (B • axis r) = B • axis (r+L) at he
    dsimp only [K]
    rw [kleinAction_klein]
    exact congrArg klein he
  have hv := (actual_origin_lifted_fan_vertex_geometry S i s.1).1
  have hw := (actual_origin_lifted_fan_vertex_geometry S i (s.1.1,γ*s.1.2)).1
  have hSeg := kleinAction_mem_segment_iff G (v s.2) (v (s.2+1)) (klein (B • axis r))
    (hv s.2).le (hv (s.2+1)).le (klein_norm_lt_one _).le
  change K (klein (B • axis r)) ∈ segment ℝ (K (v s.2)) (K (v (s.2+1))) ↔
    klein (B • axis r) ∈ segment ℝ (v s.2) (v (s.2+1)) at hSeg
  rw [hShift,←hMove,←hMove] at hSeg
  have hNe (c : ℂ) (hc : ‖c‖ = 1) (x : ℍ) : c ≠ klein x := by
    intro he
    exact (klein_norm_lt_one x).ne (he ▸ hc)
  change klein (B • axis r) ∈ openSegment ℝ (v s.2) (v (s.2+1)) ↔
    klein (B • axis (r+L)) ∈ openSegment ℝ (w s.2) (w (s.2+1))
  exact ⟨fun h => mem_openSegment_of_ne_left_right (hNe _ (hw _) _) (hNe _ (hw _) _)
    (hSeg.mpr (openSegment_subset_segment ℝ _ _ h)),
    fun h => mem_openSegment_of_ne_left_right (hNe _ (hv _) _) (hNe _ (hv _) _)
      (hSeg.mp (openSegment_subset_segment ℝ _ _ h))⟩

/-- The exact original deck action transports the original physical tile interior. -/
theorem actual_origin_axial_deck_moves_interior
    (γ : Γ) (t : Cell) (q : ℂ) (hq : ‖q‖ < 1)
    (h : q ∈ interior (actualOriginLiftedFanTriangle S i t)) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) q ∈
      interior (actualOriginLiftedFanTriangle S i (t.1,γ*t.2)) := by
  let A := (γ : SL(2, ℝ))
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  let K := kleinAction G
  let v := actualOriginLiftedFanVertex S i t
  let w := actualOriginLiftedFanVertex S i (t.1,γ*t.2)
  have hv := actual_origin_lifted_fan_vertex_geometry S i t
  have hw := actual_origin_lifted_fan_vertex_geometry S i (t.1,γ*t.2)
  have hT : actualOriginLiftedFanTriangle S i t = convexHull ℝ {v 0,v 1,v 2} := rfl
  have hU : actualOriginLiftedFanTriangle S i (t.1,γ*t.2) = convexHull ℝ {w 0,w 1,w 2} := rfl
  rw [hT,ideal_triangle_interior_iff_chord_signs _ _ _ _ hv.2] at h
  rw [hU,ideal_triangle_interior_iff_chord_signs _ _ _ _ hw.2]
  have hMove (j : Fin 3) : w j = K (v j) := actual_origin_axial_moved_corner S i γ t j
  have hSign (j k : Fin 3) (hPos : 0 < orient (v j) (v k) q) :
      0 < orient (w j) (w k) (K q) := by
    have he := (kleinAction_orient_sign_closed G _ _ _ (hv.1 j).le (hv.1 k).le hq.le).1
    rw [show G.val.det = 1 from A.det_coe,one_pow,one_mul] at he
    rw [hMove,hMove]
    exact he.mpr hPos
  exact ⟨hSign 0 1 h.1,hSign 1 2 h.2.1,hSign 2 0 h.2.2⟩

/-- An actual original hyperbolic cuff crosses at least one physical
side and its translated copy at exactly one physical period later. -/
theorem actual_origin_hyperbolic_period_starts_on_side
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    let B := conjugator (γ : SL(2, ℝ)) hγ
    let L := translationLength (γ : SL(2, ℝ))
    ∃ (r : ℝ) (s : ActualOriginLiftedDirectedSide S i),
      ActualOriginAxialSideCrosses S i B s r ∧
        ActualOriginAxialSideCrosses S i B (actualOriginAxialMovedSide S i γ s) (r+L) := by
  intro B L
  suffices he : ∃ (r : ℝ) (s : ActualOriginLiftedDirectedSide S i),
      ActualOriginAxialSideCrosses S i B s r by
    obtain ⟨r,s,hs⟩ := he
    exact ⟨r,s,hs,(actual_origin_axial_crossing_deck_period S i γ hγ s r).mp hs⟩
  by_contra! hNo
  have hL : 0 < L := translationLength_pos (γ : SL(2, ℝ)) hγ
  obtain ⟨t,ht,_⟩ := actual_origin_axial_strip_open_interval_unique_cell S i hf B 0 L hL
    (fun r _ s => hNo r s)
  let f (r : ℝ) := klein (B • axis r)
  have hfC : Continuous f := continuous_klein.comp
    ((isometry_smul ℍ B).continuous.comp isometry_axis.continuous)
  have hClosed : IsClosed (f ⁻¹' actualOriginLiftedFanTriangle S i t) := by
    apply IsClosed.preimage hfC
    unfold actualOriginLiftedFanTriangle actualOriginFramedFanTriangle
    exact ((Set.toFinite (_ : Set ℂ)).isCompact_convexHull ℝ).isClosed
  have hSub : Ioo 0 L ⊆ f ⁻¹' actualOriginLiftedFanTriangle S i t := by
    intro r hr
    change f r ∈ actualOriginLiftedFanTriangle S i t
    exact interior_subset (ht r hr)
  have hCl : Icc 0 L ⊆ f ⁻¹' actualOriginLiftedFanTriangle S i t := by
    rw [←closure_Ioo hL.ne]
    exact closure_minimal hSub hClosed
  have hAt (r : ℝ) (hr : r ∈ Icc 0 L) :
      f r ∈ interior (actualOriginLiftedFanTriangle S i t) :=
    actual_origin_axial_not_crossing_mem_interior S i B r t (hCl hr) (hNo r)
  have he := hyperbolicAxis_translates (γ : SL(2, ℝ)) hγ 0
  change (γ : SL(2, ℝ)) • (B • axis 0) = B • axis (0+L) at he
  have hShift := actual_origin_axial_deck_moves_interior S i γ t (f 0) (klein_norm_lt_one _)
    (hAt 0 ⟨le_rfl,hL.le⟩)
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (klein (B • axis 0)) ∈ _
    at hShift
  rw [kleinAction_klein] at hShift
  change klein ((γ : SL(2, ℝ)) • (B • axis 0)) ∈ _ at hShift
  rw [he,zero_add] at hShift
  have hne : t ≠ (t.1,γ*t.2) := by
    intro hEq
    have hg : t.2 = γ*t.2 := congrArg Prod.snd hEq
    have hγ₁ : γ = 1 := mul_right_cancel (hg.symm.trans (one_mul _).symm)
    norm_num [hγ₁,Matrix.trace_fin_two] at hγ
  exact Set.disjoint_left.mp (actual_origin_lifted_fan_interiors_pairwise S i hne)
    (hAt L ⟨hL.le,le_rfl⟩) hShift

end WP.V5.Brownian.BC
