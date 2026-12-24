import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicShapeCode

/-! Whenever an actual side is read from its two original triangles,
the finite paired route yields the literal intrinsic shape word for the original deck. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n k : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

/-- The exact local readout required of the original triangle's physical
edge determinants. The one positive multiplier belongs to the entire triangle. -/
def ActualOriginIntrinsicTriangleReadout (x : Fin k → ℝ) (M : ℂ → SL(2, ℝ)) : Prop :=
  ∀ t : ActualOriginLiftedFanCell S i, ∃ d : ℝ, 0 < d ∧
    ∀ a b : ℂ, a ∈ range (actualOriginLiftedFanVertex S i t) →
      b ∈ range (actualOriginLiftedFanVertex S i t) → a ≠ b →
      ∃ e : ActualOriginIntrinsicEdgeCode k, 0 < actualOriginIntrinsicEdge e x ∧
        actualOriginPhysicalLambda (M a) (M b) = d * actualOriginIntrinsicEdge e x

private theorem actual_origin_ideal_triple_corners_in_range (v : Fin 3 → ℂ) (a b c : ℂ)
    (h : (a = v 0 ∧ b = v 1 ∧ c = v 2) ∨ (a = v 1 ∧ b = v 2 ∧ c = v 0) ∨
      (a = v 2 ∧ b = v 0 ∧ c = v 1)) :
    a ∈ range v ∧ b ∈ range v ∧ c ∈ range v := by
  rcases h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact ⟨⟨0,ha.symm⟩,⟨1,hb.symm⟩,⟨2,hc.symm⟩⟩
  · exact ⟨⟨1,ha.symm⟩,⟨2,hb.symm⟩,⟨0,hc.symm⟩⟩
  · exact ⟨⟨2,ha.symm⟩,⟨0,hb.symm⟩,⟨1,hc.symm⟩⟩

private theorem actual_origin_log_ratio_factor (d a b : ℝ)
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) :
    Real.log ((d*a)/(d*b)) = Real.log a - Real.log b := by
  rw [mul_div_mul_left _ _ hd.ne',Real.log_div ha.ne' hb.ne']

set_option maxHeartbeats 1400000 in
-- Both presentations use the same two true oriented adjacent triangles and all four actual rows.
private theorem actual_origin_intrinsic_shape_side_word (x : Fin k → ℝ) (M : ℂ → SL(2, ℝ))
    (hM : ∀ u, ‖u‖ = 1 → originKleinPole (M u) = u)
    (hShape : ActualOriginIntrinsicTriangleReadout S i x M)
    (t u : ActualOriginLiftedFanCell S i) (hStep : ActualOriginLiftedFanStep S i t u)
    (Q : SL(2, ℝ)) (hQ : ActualOriginIdealTripleFrame Q (actualOriginLiftedFanVertex S i t 0)
      (actualOriginLiftedFanVertex S i t 1) (actualOriginLiftedFanVertex S i t 2)) :
    ∃ (w : Fin 3 × ActualOriginIntrinsicShearCode k × Fin 3),
      (∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x) ∧
      ActualOriginIdealTripleFrame
        (Q * actualOriginPhysicalSideWord (w.1,actualOriginIntrinsicShear w.2.1 x,w.2.2))
        (actualOriginLiftedFanVertex S i u 0) (actualOriginLiftedFanVertex S i u 1)
        (actualOriginLiftedFanVertex S i u 2) := by
  let v := actualOriginLiftedFanVertex S i t
  let w := actualOriginLiftedFanVertex S i u
  obtain ⟨_,a,b,c,d,hABC,hBAD,hHull,hHull',_⟩ := hStep
  have hv := actual_origin_lifted_fan_vertex_geometry S i t
  have hw := actual_origin_lifted_fan_vertex_geometry S i u
  have h₁ := actual_origin_equal_oriented_triangle_hulls_cyclic (v 0) (v 1) (v 2) a b c
    hv.2 hABC hHull
  have h₂ := actual_origin_equal_oriented_triangle_hulls_cyclic (w 0) (w 1) (w 2) b a d
    hw.2 hBAD hHull'
  have h₂' := actual_origin_equal_oriented_triangle_hulls_cyclic b a d (w 0) (w 1) (w 2)
    hBAD hw.2 hHull'.symm
  obtain ⟨ha,hb,hc⟩ := actual_origin_ideal_triple_corners_in_range v a b c h₁
  obtain ⟨hb',ha',hd⟩ := actual_origin_ideal_triple_corners_in_range w b a d h₂
  have hV (z : ℂ) (hz : z ∈ range v) : originKleinPole (M z) = z := by
    obtain ⟨j,rfl⟩ := hz
    exact hM _ (hv.1 j)
  have hW (z : ℂ) (hz : z ∈ range w) : originKleinPole (M z) = z := by
    obtain ⟨j,rfl⟩ := hz
    exact hM _ (hw.1 j)
  have hac : a ≠ c := by rintro rfl; rw [orient_self_left] at hABC; exact lt_irrefl 0 hABC
  have hbc : b ≠ c := by rintro rfl; rw [orient_self_right] at hABC; exact lt_irrefl 0 hABC
  have hbd : b ≠ d := by rintro rfl; rw [orient_self_left] at hBAD; exact lt_irrefl 0 hBAD
  have had : a ≠ d := by rintro rfl; rw [orient_self_right] at hBAD; exact lt_irrefl 0 hBAD
  obtain ⟨D,hD,hD'⟩ := hShape t
  obtain ⟨F,hF,hF'⟩ := hShape u
  obtain ⟨ec,hec,hEC⟩ := hD' a c ha hc hac
  obtain ⟨fc,hfc,hFC⟩ := hD' b c hb hc hbc
  obtain ⟨ed,hed,hED⟩ := hF' b d hb' hd hbd
  obtain ⟨fd,hfd,hFD⟩ := hF' a d ha' hd had
  let E : ActualOriginIntrinsicShearCode k := ![ec,fc,ed,fd]
  have hE : ∀ l, 0 < actualOriginIntrinsicEdge (E l) x := by
    intro l
    fin_cases l <;> assumption
  have hShear : actualOriginPhysicalShear (M a) (M b) (M c) (M d) =
      actualOriginIntrinsicShear E x := by
    rw [actual_origin_physical_shear_eq_two_log_ratios (M a) (M b) (M c) (M d)
      (by rwa [hV a ha,hV c hc]) (by rwa [hV b hb,hV c hc])
      (by rwa [hV b hb,hW d hd]) (by rwa [hV a ha,hW d hd]),hEC,hFC,hED,hFD,
      actual_origin_log_ratio_factor _ _ _ hD hec hfc,actual_origin_log_ratio_factor _ _ _ hF hed hfd]
    rfl
  obtain ⟨p,hP⟩ := actual_origin_ideal_triple_frame_rotate Q _ _ _ a b c hQ h₁
  let A := Q * actualOriginIdealCyclicTurn ^ p.val
  have hOpp := actual_origin_opposite_ideal_frame_eq_physical_shear A (M a) (M b) (M c) (M d)
    (by rwa [hV b hb,hV a ha,hW d hd])
    (by simpa only [hV a ha] using hP.1) (by simpa only [hV b hb] using hP.2.1)
    (by simpa only [hV c hc] using hP.2.2)
  have hOpp' : ActualOriginIdealTripleFrame (A * actualOriginShearTransition (actualOriginIntrinsicShear E x))
      b a d := by
    simpa only [ActualOriginIdealTripleFrame,hShear,hV b hb,hV a ha,hW d hd] using hOpp
  obtain ⟨q,hQ'⟩ := actual_origin_ideal_triple_frame_rotate _ b a d _ _ _ hOpp' h₂'
  exact ⟨(p,E,q),hE,by simpa only [A,actualOriginPhysicalSideWord,mul_assoc] using hQ'⟩

/-- A physical geometry with its exact relative triangle readouts has an
original finite countable route code for each deck word, in one common frame. -/
theorem actual_origin_deck_eq_intrinsic_shape_word (x : Fin k → ℝ) (M : ℂ → SL(2, ℝ))
    (hM : ∀ u, ‖u‖ = 1 → originKleinPole (M u) = u)
    (hShape : ActualOriginIntrinsicTriangleReadout S i x M)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤)
    (t : ActualOriginQuotientFanCell S i) :
    ∃ Q : SL(2, ℝ), ∀ g : S.lift.group, ∃ W : ActualOriginIntrinsicRouteCode k,
      (∀ w ∈ W, ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x) ∧
      let A := actualOriginIntrinsicRoute W x
      ((g : SL(2, ℝ)) = Q*A*Q⁻¹ ∨ (g : SL(2, ℝ)) = -(Q*A*Q⁻¹)) := by
  let T := {w : Fin 3 × ActualOriginIntrinsicShearCode k × Fin 3 //
    ∀ l, 0 < actualOriginIntrinsicEdge (w.2.1 l) x}
  let A (w : T) := actualOriginPhysicalSideWord
    (w.val.1,actualOriginIntrinsicShear w.val.2.1 x,w.val.2.2)
  have hStep (u v : ActualOriginLiftedFanCell S i) (hUV : ActualOriginLiftedFanStep S i u v)
      (Q : SL(2, ℝ)) (hQ : ActualOriginIdealTripleFrame Q (actualOriginLiftedFanVertex S i u 0)
        (actualOriginLiftedFanVertex S i u 1) (actualOriginLiftedFanVertex S i u 2)) :
      ∃ w : T, ActualOriginIdealTripleFrame (Q * A w) (actualOriginLiftedFanVertex S i v 0)
        (actualOriginLiftedFanVertex S i v 1) (actualOriginLiftedFanVertex S i v 2) := by
    obtain ⟨w,hw,hFrame⟩ := actual_origin_intrinsic_shape_side_word S i x M hM hShape u v hUV Q hQ
    exact ⟨⟨w,hw⟩,hFrame⟩
  obtain ⟨Q,hQ⟩ := actual_origin_deck_eq_lifted_develop_word S i A hStep hf t
  refine ⟨Q,fun g => ?_⟩
  obtain ⟨W,hW⟩ := hQ g
  refine ⟨W.map Subtype.val,?_,?_⟩
  · intro w hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    exact v.property
  · simpa only [actualOriginIntrinsicRoute,List.map_map,A,Function.comp_def] using hW

end WP.V5.Brownian.BC
