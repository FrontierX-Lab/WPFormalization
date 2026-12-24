import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOriginalVisitWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitEndpointShift
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedSeamEndpoints
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourPeriodClock

/-! A true occupied visit is placed on its exact increasing contour
window by a genuine original primitive cusp deck power. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem marked_window_period_shift (x : ℕ → ℝ) (i : ℕ) (l u : ℝ)
    (hi : x i ∈ Ico (0:ℝ) 1) (hi' : x (i+1) ∈ Ico (0:ℝ) 1)
    (hLt : l < u) (hWidth : u ≤ l+1)
    (hPhase : Int.fract l = x i) (hPhase' : Int.fract u = x (i+1)) :
    ∃ m : ℤ, (m:ℝ)+l = liftContourAbscissas x i ∧ (m:ℝ)+u = liftContourAbscissas x (i+1) := by
  obtain ⟨k,hk⟩ := liftContourAbscissas_int_add x i
  have hFract : Int.fract (liftContourAbscissas x i) = Int.fract l := by
    rw [hk,Int.fract_add_intCast,hPhase,Int.fract_eq_self.mpr hi]
  let m : ℤ := ⌊liftContourAbscissas x i⌋-⌊l⌋
  have hL : (m:ℝ)+l = liftContourAbscissas x i := by
    change liftContourAbscissas x i-(⌊liftContourAbscissas x i⌋:ℝ) = l-(⌊l⌋:ℝ) at hFract
    dsimp only [m]
    rw [Int.cast_sub]
    linarith only [hFract]
  have hU : (m:ℝ)+u = liftContourAbscissas x (i+1) := by
    symm
    apply liftContourAbscissas_next_unique x i
    · exact ⟨by linarith only [hL,hLt],by linarith only [hL,hWidth]⟩
    · rw [Int.fract_intCast_add,hPhase',Int.fract_eq_self.mpr hi']
  exact ⟨m,hL,hU⟩

/-- The exact marked visit of the original dual edge occupies its
corresponding increasing real interval of the original contour lift. -/
theorem finiteOrigin_marked_visit_align_real_clock (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (q : ℂ) (hq : ‖q‖ = 1)
    (x : ℕ → ℝ) (i : ℕ) (hi : x i ∈ Ico (0:ℝ) 1) (hi' : x (i+1) ∈ Ico (0:ℝ) 1) :
    finiteOriginMarkedVisitPhaseWindow t R v w q (x i) (x (i+1)) →
    let P := finiteOriginUnitFrame t R
    ∃ δ : R.cusps.lift.group,
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(δ:SL(2,ℝ)))) q = Complex.I ∧
      finiteOriginOpenVisitOccupied t R v w 1 δ
        (liftContourAbscissas x i) (liftContourAbscissas x (i+1)) := by
  rintro ⟨δ,l,u,hMark,hLt,hWidth,hPhase,hPhase',hOcc⟩ P
  obtain ⟨m,hL,hU⟩ := marked_window_period_shift x i l u hi hi' hLt hWidth hPhase hPhase'
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  refine ⟨p^m*δ,(finiteOrigin_marked_frame_int_shift t R p δ m hForm).2 q hq hMark,?_⟩
  rw [←hL,←hU]
  exact finiteOrigin_occupied_visit_window_int_shift t R v w 1 p δ hp hForm m l u hOcc

/-- After placement in the increasing real clock, the two coordinates are
exactly those of the same developed finite or ideal endpoints. The
companion frame is the other genuine marked visit of that same seam. -/
theorem finiteOrigin_directed_marked_visit_align_real_clock (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k)
    (dir : Bool) (ε : R.cusps.lift.group)
    (x : ℕ → ℝ) (i : ℕ) (hi : x i ∈ Ico (0:ℝ) 1) (hi' : x (i+1) ∈ Ico (0:ℝ) 1) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,1)
    let D (u : Vertex (.inl t.val)) := finiteOriginKleinDualCenter t R (u,1)
    let A := (if dir then G (j+1) else G j)
    let B := (if dir then G j else G (j+1))
    let l := liftContourAbscissas x i
    let u := liftContourAbscissas x (i+1)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(ε:SL(2,ℝ)))) B = Complex.I →
    finiteOriginDirectedPhaseWindow t R v w dir A (x i) (x (i+1)) →
    ∃ δ : R.cusps.lift.group, let S := P⁻¹*(δ:SL(2,ℝ))
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) A = Complex.I ∧
      l = finiteOriginKleinRootAbscissa S (D (if dir then v else w)) ∧
      u = finiteOriginKleinRootAbscissa S (D (if dir then w else v)) ∧
      finiteOriginOpenVisitOccupied t R v w 1 δ l u := by
  intro P G D A B l u hOpp hWindow
  obtain ⟨δ,l₀,u₀,hMark,hLt,hWidth,hPhase,hPhase',hL₀,hU₀,hOcc⟩ := hWindow
  obtain ⟨m,hL,hU⟩ := marked_window_period_shift x i l₀ u₀ hi hi' hLt hWidth hPhase hPhase'
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let S₀ := P⁻¹*(δ:SL(2,ℝ))
  let S := P⁻¹*((p^m*δ:R.cusps.lift.group):SL(2,ℝ))
  have hA : ‖A‖ = 1 := by
    dsimp only [A]
    split <;> exact finiteOriginKleinTileCorner_norm t R (v,1) _
  have hValid (z : Vertex (.inl t.val)) (hz : z = v ∨ z = w) :
      D z ∈ closedBall (0:ℂ) 1 ∧ kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S₀) (D z) ≠ Complex.I := by
    cases dir
    · obtain ⟨hZ,hZ₀,_⟩ := actual_finite_ordinary_marked_visit_endpoints_valid t R hN v w j k hSide
        1 δ ε hMark hOpp z hz
      exact ⟨hZ,hZ₀⟩
    · obtain ⟨hZ,_,hZ₀⟩ := actual_finite_ordinary_marked_visit_endpoints_valid t R hN v w j k hSide
        1 ε δ hOpp hMark z hz
      exact ⟨hZ,hZ₀⟩
  have hShift (z : Vertex (.inl t.val)) (hz : z = v ∨ z = w) :
      finiteOriginKleinRootAbscissa S (D z) = (m:ℝ)+finiteOriginKleinRootAbscissa S₀ (D z) :=
    finiteOrigin_marked_endpoint_int_shift t R p δ m hForm (D z) (hValid z hz).1 (hValid z hz).2
  have hDir : (if dir then v else w) = v ∨ (if dir then v else w) = w := by cases dir <;> simp
  have hDir' : (if dir then w else v) = v ∨ (if dir then w else v) = w := by cases dir <;> simp
  refine ⟨p^m*δ,(finiteOrigin_marked_frame_int_shift t R p δ m hForm).2 A hA hMark,?_,?_,?_⟩
  · exact hL.symm.trans ((congrArg (fun r : ℝ => (m:ℝ)+r) hL₀).trans (hShift _ hDir).symm)
  · exact hU.symm.trans ((congrArg (fun r : ℝ => (m:ℝ)+r) hU₀).trans (hShift _ hDir').symm)
  · change finiteOriginOpenVisitOccupied t R v w 1 (p^m*δ)
      (liftContourAbscissas x i) (liftContourAbscissas x (i+1))
    rw [←hL,←hU]
    exact finiteOrigin_occupied_visit_window_int_shift t R v w 1 p δ hp hForm m l₀ u₀ hOcc

end WP.V5.Brownian.BC
