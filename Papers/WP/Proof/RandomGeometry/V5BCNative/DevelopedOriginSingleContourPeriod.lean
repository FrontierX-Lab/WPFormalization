import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginIndexedContourClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginAlignedVisitPhases
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitStripGeometry

/-! The positive-abscissa development of the original opposite contour
goes once around the original primitive cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups unitInterval
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- A constructed directed visit of the original red boundary retains
its exact two endpoint coordinates, the actual companion root mark and
the occupied strip in the original cut. -/
structure FiniteOriginIndexedRedVisit (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (q : List Bool × Bool) (l u : ℝ) where
  parent : Vertex (.inl t.val)
  child : Vertex (.inl t.val)
  deck : R.cusps.lift.group
  companionDeck : R.cusps.lift.group
  parent_eq : parent.val = tagParent q.1
  child_eq : child.val = some q.1
  adjacent : AdjacentSides (.inl t.val) parent (tagParentSide q.1) child 0
  mark :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((finiteOriginUnitFrame t R)⁻¹*(deck:SL(2,ℝ))))
      (if q.2 then finiteOriginKleinTileCorner t R (parent,1) (tagParentSide q.1+1)
       else finiteOriginKleinTileCorner t R (parent,1) (tagParentSide q.1)) = Complex.I
  companionMark :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((finiteOriginUnitFrame t R)⁻¹*(companionDeck:SL(2,ℝ))))
      (if q.2 then finiteOriginKleinTileCorner t R (parent,1) (tagParentSide q.1)
       else finiteOriginKleinTileCorner t R (parent,1) (tagParentSide q.1+1)) = Complex.I
  start_eq : l = finiteOriginKleinRootAbscissa ((finiteOriginUnitFrame t R)⁻¹*(deck:SL(2,ℝ)))
    (finiteOriginKleinDualCenter t R ((if q.2 then parent else child),1))
  end_eq : u = finiteOriginKleinRootAbscissa ((finiteOriginUnitFrame t R)⁻¹*(deck:SL(2,ℝ)))
    (finiteOriginKleinDualCenter t R ((if q.2 then child else parent),1))
  occupied : finiteOriginOpenVisitOccupied t R parent child 1 deck l u

/-- Relative matrix from the real clock frame to the other marked root. -/
def FiniteOriginIndexedRedVisit.toCompanion {t : StrictFiniteTree 0} {R : FiniteRealization t.val}
    {q : List Bool × Bool} {l u : ℝ} (v : FiniteOriginIndexedRedVisit t R q l u) : SL(2,ℝ) :=
  let P := finiteOriginUnitFrame t R
  (P⁻¹*(v.companionDeck:SL(2,ℝ))) * (P⁻¹*(v.deck:SL(2,ℝ)))⁻¹

theorem FiniteOriginIndexedRedVisit.strip {t : StrictFiniteTree 0} {R : FiniteRealization t.val}
    {q : List Bool × Bool} {l u : ℝ} (v : FiniteOriginIndexedRedVisit t R q l u)
    (hN : 2 ≤ t.val.1.numLeaves) (hLU : l < u) :
    finiteOriginMarkedVisitStripGeometry t R v.toCompanion l u := by
  let j := tagParentSide q.1
  have hMark := v.mark
  have hComp := v.companionMark
  by_cases h : q.2 = true
  · simp only [h,ite_true] at hMark hComp
    have hStrip := (actual_finite_ordinary_marked_visit_strip_geometry
      t R hN v.parent v.child j 0 v.adjacent 1 v.companionDeck v.deck hComp hMark).2 l u hLU v.occupied
    simpa only [FiniteOriginIndexedRedVisit.toCompanion,mul_inv_rev,inv_inv] using hStrip
  · simp only [h] at hMark hComp
    exact (actual_finite_ordinary_marked_visit_strip_geometry
      t R hN v.parent v.child j 0 v.adjacent 1 v.deck v.companionDeck hMark hComp).1 l u hLU v.occupied

/-- Lift all exact directed visit rows to one original primitive period.
One jointly Borel phase family is used for every row and the clock. -/
theorem original_finiteOrigin_indexed_directed_red_visits (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      Measurable (fun q : StrictFiniteTree 0 × ContourCornerTag => f q.1 q.2) ∧
      (∀ t, f t none = 0) ∧ (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      ∀ (t : StrictFiniteTree 0) (_hN : 2 ≤ t.val.1.numLeaves),
        let D := (finiteContourOppositeVisits t.val).length
        let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
        ∃ _ : (i : Fin D) →
          FiniteOriginIndexedRedVisit t (F.realize t) (finiteOppositeVisitAt t.val i)
            (x i.val) (x (i.val+1)), x D = 1 := by
  classical
  obtain ⟨f,hF,hZero,hRange,hSpec⟩ := exists_finiteOrigin_borel_directed_visit_phases F
  refine ⟨f,hF,hZero,hRange,?_⟩
  intro t hN D x
  let R := F.realize t
  let P := finiteOriginUnitFrame t R
  let Q (i : ℕ) := finiteOppositeVisitAt t.val i
  let α (i : ℕ) := finiteOriginIndexedVisitPhase f t i
  let T := decode t.val.1 t.val.2
  have ha (i : ℕ) : α i ∈ Ico (0:ℝ) 1 := hRange _ _
  have hRows (i : Fin D) :
      Nonempty (FiniteOriginIndexedRedVisit t R (Q i) (x i.val) (x (i.val+1))) := by
    let q := Q i
    let j := tagParentSide q.1
    obtain ⟨v,w,hv,hw,hSide⟩ := finiteOrigin_actual_contour_address_side_pair t q.1
      (finiteContourOppositeVisits_valid_address t.val q (finiteOppositeVisitAt_mem i.isLt))
    let G := finiteOriginKleinTileCorner t R (v,1)
    let A := if q.2 then G (j+1) else G j
    let B := if q.2 then G j else G (j+1)
    obtain ⟨hNeg,hPos⟩ := hSpec t hN v w j 0 hSide
    have hDir : finiteOriginDirectedPhaseWindow t R v w q.2 A
        (f t (contourVisitStartTag T q)) (f t (contourVisitEndTag T q)) := by
      have h0 (dir : Bool) : finiteOriginDirectedPhaseWindow t R v w dir
          (if dir then G (j+1) else G j)
          (f t (contourVisitStartTag T (q.1,dir))) (f t (contourVisitEndTag T (q.1,dir))) := by
        cases dir
        · simpa only [contourVisitStartTag,contourVisitEndTag,Bool.false_eq_true,ite_false,Prod.fst,
            Prod.snd,zero_add,finiteOrigin_actual_vertex_cornerTag_eq_contour,hv,hw,j] using hNeg
        · simpa only [contourVisitStartTag,contourVisitEndTag,ite_true,Prod.fst,Prod.snd,
            finiteOrigin_actual_vertex_cornerTag_eq_contour,hv,hw,j] using hPos
      exact h0 q.2
    have hComp : ∃ ε : R.cusps.lift.group,
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(ε:SL(2,ℝ)))) B = Complex.I := by
      by_cases h : q.2 = true
      · obtain ⟨ε,l,u,hPole,_⟩ := hNeg.toPhaseWindow
        exact ⟨ε,by simpa only [B,h,ite_true] using hPole⟩
      · obtain ⟨ε,l,u,hPole,_⟩ := hPos.toPhaseWindow
        exact ⟨ε,by simpa only [B,h,Bool.false_eq_true,ite_false] using hPole⟩
    obtain ⟨ε,hε⟩ := hComp
    have hWin : finiteOriginDirectedPhaseWindow t R v w q.2 A (α i) (α (i.val+1)) := by
      rw [show α (i.val+1) = f t (contourVisitEndTag T q) from
        finiteOriginIndexedVisitPhase_next f t i.isLt]
      exact hDir
    obtain ⟨δ,hδ,hStart,hEnd,hOcc⟩ := finiteOrigin_directed_marked_visit_align_real_clock
      t R hN v w j 0 hSide q.2 ε α i.val (ha i) (ha (i.val+1)) hε hWin
    exact ⟨⟨v,w,δ,ε,hv,hw,hSide,hδ,hε,hStart,hEnd,hOcc⟩⟩
  let row (i : Fin D) := (hRows i).some
  have hZero' : x 0 = 0 := (finiteOriginIndexedVisitPhase_initial f t).trans (hZero t)
  have hD : 0 < D := finiteContourOppositeVisits_length_pos t.val
  have hClosure : ∃ k : ℤ, x D = x 0+k := by
    obtain ⟨k,hk⟩ := liftContourAbscissas_int_add α D
    refine ⟨k,?_⟩
    change x D = α D+k at hk
    rw [hk,show α D = f t none from finiteOriginIndexedVisitPhase_closing f t,
      hZero t,hZero']
  have hInj : InjOn Int.fract (⋃ i : Fin D, Ioo (x i.val) (x (i.val+1))) := by
    intro l hl u hu he
    obtain ⟨i,hi⟩ := mem_iUnion.mp hl
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    let A := row i
    let v := A.parent
    let w := A.child
    let δ := A.deck
    have hw := A.child_eq
    have hSide := A.adjacent
    have hPole := A.mark
    have hOcc := A.occupied
    let B := row j
    let v' := B.parent
    let w' := B.child
    let ε := B.deck
    have hw' := B.child_eq
    have hSide' := B.adjacent
    have hPole' := B.mark
    have hOcc' := B.occupied
    have hEq := (finiteOrigin_actual_opposite_visit_windows_phase_separate t R hN (Q i) (Q j)
      v w v' w' hw hw' hSide hSide' δ ε _ _ _ _ hPole hPole' hOcc hOcc' l hi u hj he).1
    have hj' : j = i :=
      Fin.ext (finiteOppositeVisitAt_inj_on_indices j.isLt i.isLt hEq.symm)
    subst j
    exact (finiteOrigin_actual_opposite_visit_windows_phase_separate t R hN (Q i) (Q i)
      v w v w hw hw hSide hSide δ δ _ _ _ _ hPole hPole hOcc hOcc l hi u hj he).2 rfl
  have hPeriod : x D = x 0+1 :=
    contour_period_eq_one x D (strictMono_liftContourAbscissas α hD) hClosure hInj
  exact ⟨row,by simpa only [hZero',zero_add] using hPeriod⟩


/-- The exact open occupancy version of the original one-period clock. -/
theorem original_finiteOrigin_indexed_open_visit_windows (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      Measurable (fun q : StrictFiniteTree 0 × ContourCornerTag => f q.1 q.2) ∧
      (∀ t, f t none = 0) ∧ (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      ∀ (t : StrictFiniteTree 0) (_hN : 2 ≤ t.val.1.numLeaves),
        let D := (finiteContourOppositeVisits t.val).length
        let x := liftContourAbscissas (finiteOriginIndexedVisitPhase f t)
        let R := F.realize t
        let P := finiteOriginUnitFrame t R
        x D = 1 ∧ ∀ i : Fin D,
          let q := finiteOppositeVisitAt t.val i
          ∃ (v w : Vertex (.inl t.val)) (δ : R.cusps.lift.group),
            v.val = tagParent q.1 ∧ w.val = some q.1 ∧
            AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(δ:SL(2,ℝ))))
              (if q.2 then finiteOriginKleinTileCorner t R (v,1) (tagParentSide q.1+1)
               else finiteOriginKleinTileCorner t R (v,1) (tagParentSide q.1)) = Complex.I ∧
            finiteOriginOpenVisitOccupied t R v w 1 δ (x i.val) (x (i.val+1)) := by
  obtain ⟨f,hF,hZero,hRange,hRows⟩ := original_finiteOrigin_indexed_directed_red_visits F
  refine ⟨f,hF,hZero,hRange,?_⟩
  intro t hN D x R P
  obtain ⟨rows,hClock⟩ := hRows t hN
  exact ⟨hClock,fun i => ⟨(rows i).parent,(rows i).child,(rows i).deck,(rows i).parent_eq,
    (rows i).child_eq,(rows i).adjacent,(rows i).mark,(rows i).occupied⟩⟩

end WP.V5.Brownian.BC
