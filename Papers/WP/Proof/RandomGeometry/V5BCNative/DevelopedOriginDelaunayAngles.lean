import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSeamDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.FiniteAddressBridge

/-! Strict Delaunay opening across the actual original cubic seams. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot

private theorem actual_trace_finite_strict_cell (t : StrictFiniteTree 0) (p : List Bool)
    (q : TraceState × ℝ) (hq : trace (.inl t.val) p = some q) :
    ∃ (s : Shape) (x : Coordinates s) (θ : ℝ),
      q.1 = TraceState.finite (decode s x) ∧ StrictAdmissible θ s x := by
  induction p using List.reverseRecOn generalizing q with
  | nil =>
    have he : q = (TraceState.finite (decode t.val.1 t.val.2),0) := Option.some.inj hq.symm
    exact ⟨t.val.1,t.val.2,0,congrArg Prod.fst he,t.property⟩
  | append_singleton p b ih =>
    change List.foldl _ _ (p ++ [b]) = some q at hq
    rw [List.foldl_append] at hq
    change (trace (.inl t.val) p).bind (fun z => (nextState (.inl t.val) b z.1).map
      (fun r => (r.1,z.2+r.2))) = some q at hq
    cases hTrace : trace (.inl t.val) p with
    | none => simp [hTrace] at hq
    | some r =>
      obtain ⟨s,x,θ,hr,hs⟩ := ih r hTrace
      cases s with
      | nil => simp [hTrace,hr,decode,nextState] at hq
      | node a l r' =>
        cases a
        obtain ⟨_,_,_,_,_,_,hl,hR⟩ := hs
        cases b
        · simp only [hTrace,Option.bind_some,hr,decode,nextState,Bool.false_eq_true,
            ite_false,Option.map_some,Option.some.injEq] at hq
          subst q
          exact ⟨l,leftCoordinates l r' x,(firstAngles l r' x).1,rfl,hl⟩
        · simp only [hTrace,Option.bind_some,hr,decode,nextState,ite_true,
            Option.map_some,Option.some.injEq] at hq
          subst q
          exact ⟨r',rightCoordinates l r' x,(firstAngles l r' x).2,rfl,hR⟩

private theorem child_trace_append (t : FiniteTree) (p : List Bool) (b : Bool) :
    trace (.inl t) (p++[b]) = (trace (.inl t) p).bind (fun z =>
      (nextState (.inl t) b z.1).map (fun r => (r.1,z.2+r.2))) := by
  simp only [trace,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- The sum of the two original angles opposite a true cubic seam is
strictly below pi in the actual strict tree, using its literal addresses. -/
theorem actual_adjacent_cubic_opposite_angles_sum_lt_pi (t : StrictFiniteTree 0)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab)
    (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) :
    cubicSeamOppositeAngle ab j + cubicSeamOppositeAngle ef k < Real.pi := by
  obtain ⟨hk,p,hWPath,hr | hn⟩ := hSide
  · simp [vertexAngles,hr.2.1] at hV
  obtain ⟨a,b,hp,hv,hj⟩ := hn
  subst k j p
  cases hTrace : trace (.inl t.val) a with
  | none => simp [vertexAngles,hv,hTrace] at hV
  | some r =>
    obtain ⟨s,x,θ,hShape,hStrict⟩ := actual_trace_finite_strict_cell t a r hTrace
    cases s with
    | nil => simp [vertexAngles,hv,hTrace,hShape,decode,nodeAngles] at hV
    | node u l r' =>
      cases u
      have hFirst : firstAngles l r' x = ab := by
        simpa [vertexAngles,hv,hTrace,hShape,decode,nodeAngles] using hV
      cases b
      · have hChild : vertexAngles (.inl t.val) w =
            nodeAngles (.inl t.val) (.finite (decode l (leftCoordinates l r' x))) := by
          simp [vertexAngles,hWPath,child_trace_append,hTrace,hShape,decode,nodeAngles,nextState]
        have hL := hStrict.2.2.2.2.2.2.1
        rw [hChild] at hW
        rw [hFirst] at hL
        cases l with
        | nil => simp [decode,nodeAngles] at hW
        | node bu ll lr =>
          cases bu
          have hNext : firstAngles ll lr (leftCoordinates (.node () ll lr) r' x) = ef := by
            simpa [decode,nodeAngles] using hW
          have hAngle := hL.2.2.2.2.1
          rw [hNext] at hAngle
          simp [cubicSeamOppositeAngle]
          linarith only [hAngle]
      · have hChild : vertexAngles (.inl t.val) w =
            nodeAngles (.inl t.val) (.finite (decode r' (rightCoordinates l r' x))) := by
          simp [vertexAngles,hWPath,child_trace_append,hTrace,hShape,decode,nodeAngles,nextState]
        have hR := hStrict.2.2.2.2.2.2.2
        rw [hChild] at hW
        rw [hFirst] at hR
        cases r' with
        | nil => simp [decode,nodeAngles] at hW
        | node bu rl rr =>
          cases bu
          have hNext : firstAngles rl rr (rightCoordinates l (.node () rl rr) x) = ef := by
            simpa [decode,nodeAngles] using hW
          have hAngle := hR.2.2.2.2.1
          rw [hNext] at hAngle
          simp [cubicSeamOppositeAngle]
          linarith only [hAngle]

end WP.V5.Brownian.BC
