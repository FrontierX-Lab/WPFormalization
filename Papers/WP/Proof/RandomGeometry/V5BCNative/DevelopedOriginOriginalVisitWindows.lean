import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginConnectedVisitPhases
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourCornerTags

/-! The actual positive red development reads exactly the original
right-first contour's directed labels and endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FirstCut CyclicReroot
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

/-- The actual original atlas tag agrees with the literal contour
tag from the same original angle tree and address. -/
theorem finiteOrigin_actual_vertex_cornerTag_eq_contour (t : StrictFiniteTree 0)
    (v : Vertex (.inl t.val)) (j : Fin 3) :
    finiteOriginRedVertexCornerTag t v j = contourCornerTag (decode t.val.1 t.val.2) v.val j := by
  cases hp : v.val with
  | none => simp only [finiteOriginRedVertexCornerTag,contourCornerTag,hp,Option.map_none]
  | some p =>
    have hAngles : vertexAngles (.inl t.val) v =
        (treeAfter (decode t.val.1 t.val.2) p).bind treeRootAngles := by
      unfold vertexAngles
      rw [hp]
      change (trace (.inl t.val) p).bind (fun q => nodeAngles (.inl t.val) q.1) = _
      rw [nodeAngles_projectTraceTree,projectTraceTree_trace]
    simp only [finiteOriginRedVertexCornerTag,contourCornerTag,hp,hAngles,Option.map_some]
    cases ht : treeAfter (decode t.val.1 t.val.2) p with
    | none => rfl
    | some T => cases T <;> rfl

/-- A label on the opposite traversal is a valid edge in the original
actual atlas, with both directions using the same address. -/
theorem finiteContourOppositeVisits_valid_address (t : FiniteTree) (q : List Bool × Bool)
    (hq : q ∈ finiteContourOppositeVisits t) : ValidAddress (.inl t) q.1 := by
  classical
  change q ∈ contourOppositeVisits (decode t.1 t.2) at hq
  rw [contourOppositeVisits_eq_reverse] at hq
  obtain ⟨u,hu,hQ⟩ := List.mem_map.mp hq
  have hU : u ∈ finiteContourEdgeVisits t := List.mem_reverse.mp hu
  have hQ' := congrArg (fun r : List Bool × Bool => r.1) hQ
  change u.1 = q.1 at hQ'
  have hMem : u ∈ (finiteContourEdgeVisits t).filter (fun r => decide (r.1 = q.1)) :=
    List.mem_filter.mpr ⟨hU,by simp [hQ']⟩
  rw [finiteContourEdgeVisits_filter_actual_edge] at hMem
  by_contra h
  rw [ite_eq_right h] at hMem
  exact List.not_mem_nil hMem

/-- The original contour address is the actual incoming atlas pair
of the same two triangles and has exactly its parent-side label. -/
theorem finiteOrigin_actual_contour_address_side_pair (t : StrictFiniteTree 0)
    (p : List Bool) (hp : ValidAddress (.inl t.val) p) :
    ∃ (v w : Vertex (.inl t.val)), v.val = tagParent p ∧ w.val = some p ∧
      AdjacentSides (.inl t.val) v (tagParentSide p) w 0 := by
  cases p using List.reverseRecOn with
  | nil =>
    exact ⟨rootVertex _,addressVertex _ [] hp,rfl,rfl,rfl,[],rfl,.inl ⟨rfl,rfl,rfl⟩⟩
  | append_singleton p b =>
    have hP : ValidAddress (.inl t.val) p := by
      unfold ValidAddress at hp ⊢
      rw [FirstCut.trace_append_one] at hp
      cases ht : trace (.inl t.val) p with
      | none => simp [ht] at hp
      | some s => rfl
    have hTag : tagParent (p++[b]) = some p := by
      cases p with
      | nil => rfl
      | cons hd tl =>
        change some (((hd::tl)++[b]).dropLast) = some (hd::tl)
        rw [List.dropLast_concat]
    have hSide : tagParentSide (p++[b]) = if b then 2 else 1 := by
      cases b <;> simp [tagParentSide]
    refine ⟨addressVertex _ p hP,addressVertex _ (p++[b]) hp,hTag.symm,rfl,?_⟩
    rw [hSide]
    exact ⟨rfl,p++[b],rfl,.inr ⟨p,b,rfl,rfl,rfl⟩⟩

/-- Every directed visit of the literal opposite contour has its true
occupied physical interval, with the exact measurable two endpoint
phases and the correct pole in the same original edge. -/
theorem exists_finiteOrigin_actual_directed_contour_visit_windows (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      Measurable (fun q : StrictFiniteTree 0 × ContourCornerTag => f q.1 q.2) ∧
      (∀ t, f t none = 0) ∧ (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      ∀ (t : StrictFiniteTree 0) (_hN : 2 ≤ t.val.1.numLeaves) (q : List Bool × Bool),
        q ∈ finiteContourOppositeVisits t.val →
        let R := F.realize t
        let T := decode t.val.1 t.val.2
        ∃ (v w : Vertex (.inl t.val)),
          v.val = tagParent q.1 ∧ w.val = some q.1 ∧
          AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
          finiteOriginDirectedPhaseWindow t R v w q.2
            (finiteOriginKleinTileCorner t R (v,1)
              (if q.2 then tagParentSide q.1+1 else tagParentSide q.1))
            (f t (contourVisitStartTag T q)) (f t (contourVisitEndTag T q)) := by
  obtain ⟨f,hf,hZ,hRange,hSpec⟩ := exists_finiteOrigin_borel_directed_visit_phases F
  refine ⟨f,hf,hZ,hRange,fun t hN q hq => ?_⟩
  obtain ⟨v,w,hV,hW,hSide⟩ := finiteOrigin_actual_contour_address_side_pair t q.1
    (finiteContourOppositeVisits_valid_address t.val q hq)
  obtain ⟨hUp,hDown⟩ := hSpec t hN v w (tagParentSide q.1) 0 hSide
  refine ⟨v,w,hV,hW,hSide,?_⟩
  rcases q with ⟨p,dir⟩
  cases dir
  · simpa only [contourVisitStartTag,contourVisitEndTag,Bool.false_eq_true,ite_false,
      Prod.fst,Prod.snd,zero_add,finiteOrigin_actual_vertex_cornerTag_eq_contour,hV,hW] using hUp
  · simpa only [contourVisitStartTag,contourVisitEndTag,ite_true,Prod.fst,Prod.snd,
      finiteOrigin_actual_vertex_cornerTag_eq_contour,hV,hW] using hDown

/-- Every directed visit of the literal opposite contour has its true
occupied physical interval, with the exact measurable two endpoint
phases and the correct pole in the same original edge. -/
theorem exists_finiteOrigin_actual_opposite_contour_visit_windows (F : ClassicalFiniteGeometrySource) :
    ∃ f : StrictFiniteTree 0 → ContourCornerTag → ℝ,
      Measurable (fun q : StrictFiniteTree 0 × ContourCornerTag => f q.1 q.2) ∧
      (∀ t, f t none = 0) ∧ (∀ t a, f t a ∈ Ico (0:ℝ) 1) ∧
      ∀ (t : StrictFiniteTree 0) (_hN : 2 ≤ t.val.1.numLeaves) (q : List Bool × Bool),
        q ∈ finiteContourOppositeVisits t.val →
        let R := F.realize t
        let T := decode t.val.1 t.val.2
        ∃ (v w : Vertex (.inl t.val)),
          v.val = tagParent q.1 ∧ w.val = some q.1 ∧
          AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0 ∧
          finiteOriginMarkedVisitPhaseWindow t R v w
            (finiteOriginKleinTileCorner t R (v,1)
              (if q.2 then tagParentSide q.1+1 else tagParentSide q.1))
            (f t (contourVisitStartTag T q)) (f t (contourVisitEndTag T q)) := by
  obtain ⟨f,hf,hZ,hRange,hSpec⟩ := exists_finiteOrigin_actual_directed_contour_visit_windows F
  refine ⟨f,hf,hZ,hRange,fun t hN q hq => ?_⟩
  obtain ⟨v,w,hV,hW,hSide,hWin⟩ := hSpec t hN q hq
  exact ⟨v,w,hV,hW,hSide,hWin.toPhaseWindow⟩

/-- Each genuinely directed original visit occurs only once in the
literal opposite traversal. -/
theorem finiteContourOppositeVisits_nodup (t : FiniteTree) :
    (finiteContourOppositeVisits t).Nodup := by
  unfold finiteContourOppositeVisits
  rw [contourOppositeVisits_eq_reverse]
  apply List.Nodup.map
  · intro x y h
    have h₁ := congrArg (fun q : List Bool × Bool => q.1) h
    have h₂ := congrArg (fun q : List Bool × Bool => q.2) h
    change x.1 = y.1 at h₁
    change (!x.2) = (!y.2) at h₂
    exact Prod.ext h₁ (Bool.not_injective h₂)
  · exact List.nodup_reverse.mpr (contourEdgeVisits_nodup _)

/-- If two occupied open windows of the original opposite contour
have the same phase, they are attached to exactly the same directed
visit. Within one fixed visit lift their abscissas then agree. -/
theorem finiteOrigin_actual_opposite_visit_windows_phase_separate (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (q q' : List Bool × Bool) (v w v' w' : Vertex (.inl t.val))
    (hw : w.val = some q.1) (hw' : w'.val = some q'.1)
    (hSide : AdjacentSides (.inl t.val) v (tagParentSide q.1) w 0)
    (hSide' : AdjacentSides (.inl t.val) v' (tagParentSide q'.1) w' 0)
    (δ ε : R.cusps.lift.group) (a b a' b' : ℝ) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let j := tagParentSide q.1
    let j' := tagParentSide q'.1
    let G := finiteOriginKleinTileCorner t R (v,1)
    let H := finiteOriginKleinTileCorner t R (v',1)
    let A := if q.2 then G (j+1) else G j
    let B := if q'.2 then H (j'+1) else H j'
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) A = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) B = Complex.I →
    finiteOriginOpenVisitOccupied t R v w 1 δ a b →
    finiteOriginOpenVisitOccupied t R v' w' 1 ε a' b' →
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a' b', Int.fract x = Int.fract y →
      q = q' ∧ (δ = ε → x = y) := by
  intro P S T j j' G H A B hA hB hOcc hOcc' x hx y hy hPhase
  let m : ℤ := ⌊y⌋-⌊x⌋
  have hm : y = x+(m:ℝ) := by
    change x-(⌊x⌋:ℝ) = y-(⌊y⌋:ℝ) at hPhase
    dsimp only [m]
    rw [Int.cast_sub]
    linarith only [hPhase]
  have hAN : ‖A‖ = 1 := by
    dsimp only [A]
    split <;> exact finiteOriginKleinTileCorner_norm t R _ _
  have hBN : ‖B‖ = 1 := by
    dsimp only [B]
    split <;> exact finiteOriginKleinTileCorner_norm t R _ _
  obtain ⟨rfl,hW,hAB,hEq⟩ := finiteOrigin_occupied_open_windows_period_separate t R hN
    v w v' w' j 0 j' 0 hSide hSide' 1 δ ε A B hAN hBN a b a' b' hA hB hOcc hOcc' x hx y hy m hm
  have hAddress : q.1 = q'.1 := Option.some.inj (hw.symm.trans ((congrArg Subtype.val hW).trans hw'))
  refine ⟨Prod.ext hAddress ?_,fun hh => (hEq hh).1⟩
  obtain ⟨c,d,hc,hd,hNe⟩ := actual_finite_ordinary_seam_origin_sites t R hN v w j 0 hSide 1
  have hNot : G j ≠ G (j+1) := by
    change finiteOriginKleinTileCorner t R (v,1) j ≠ finiteOriginKleinTileCorner t R (v,1) (j+1)
    rwa [←hc,←hd]
  rcases q with ⟨p,dir⟩
  rcases q' with ⟨p',dir'⟩
  change p = p' at hAddress
  subst p'
  change (if dir then G (j+1) else G j) = (if dir' then G (j+1) else G j) at hAB
  cases dir <;> cases dir' <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hAB
  all_goals first | rfl | exact (hNot hAB).elim | exact (hNot hAB.symm).elim

end WP.V5.Brownian.BC
