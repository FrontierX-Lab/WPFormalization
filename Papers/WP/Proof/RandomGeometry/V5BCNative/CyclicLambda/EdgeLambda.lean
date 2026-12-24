import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.All

/-! Exact agreement of actual lambda lengths at the two sides of every
actual tree edge, from the SAME stored trace/log/sine formulas. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def outgoingIncrement (ab : ℝ × ℝ) (b : Bool) : ℝ :=
  if b then rightLabelIncrement ab.1 ab.2 else leftLabelIncrement ab.1 ab.2

theorem nextState_increment (c : Code) (b : Bool) (st : TraceState) (r : TraceState × ℝ)
    (hn : nextState c b st = some r) :
    ∃ ab, nodeAngles c st = some ab ∧ r.2 = outgoingIncrement ab b := by
  cases st with
  | finite t =>
    cases t with
    | nil => simp [nextState] at hn
    | node ab l rr =>
      cases b <;> simp only [nextState,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at hn
      all_goals subst r; exact ⟨ab,rfl,rfl⟩
  | spine k =>
    cases c with
    | inl t => simp [nextState] at hn
    | inr w =>
      dsimp [nextState] at hn
      split at hn
      all_goals cases hn; exact ⟨spineAngles (w.val k),rfl,rfl⟩

theorem trace_append_step (c : Code) (p : List Bool) (b : Bool) :
    trace c (p++[b]) = (trace c p).bind (fun q => (nextState c b q.1).map
      (fun r => (r.1,q.2+r.2))) := by
  unfold trace
  rw [List.foldl_append]
  rfl

theorem vertexLambdas_zero (c : Code) (v : Vertex c) : vertexLambdas c v 0 = incomingLambda c v := by
  unfold vertexLambdas
  cases vertexAngles c v <;> simp

theorem actual_AdjacentSides_lambda (c : Code) (hc : ValidCode c)
    (v : Vertex c) (j : Fin 3) (w : Vertex c) (k : Fin 3) (he : AdjacentSides c v j w k) :
    vertexLambdas c v j = vertexLambdas c w k := by
  rcases he with ⟨hk,p,hw,hrest⟩
  subst k
  rcases hrest with ⟨hp,hv,hj⟩ | ⟨q,b,hp,hv,hj⟩
  · subst p
    subst j
    rw [vertexLambdas_zero,vertexLambdas_zero]
    have hLv : incomingLabel c v = 0 := by simp [incomingLabel,hv]
    have hLw : incomingLabel c w = 0 := by simp [incomingLabel,hw,trace]
    simp only [incomingLambda,hLv,hLw]
  · subst p
    subst j
    have hvalid : ValidAddress c q := by simpa only [hv] using v.property
    cases ht : trace c q with
    | none => simp [ValidAddress,ht] at hvalid
    | some z =>
      have hchild : ValidAddress c (q++[b]) := by simpa only [hw] using w.property
      cases hn : nextState c b z.1 with
      | none => simp [ValidAddress,trace_append_step,ht,hn] at hchild
      | some r =>
        obtain ⟨ab,hab,hinc⟩ := nextState_increment c b z.1 r hn
        have hLv : incomingLabel c v = z.2 := by simp [incomingLabel,hv,ht]
        have hLw : incomingLabel c w = z.2+r.2 := by
          simp [incomingLabel,hw,trace_append_step,ht,hn]
        have hAv : vertexAngles c v = some ab := by simp [vertexAngles,hv,ht,hab]
        let corner : Corner c v := ⟨(if b then (2 : Fin 3) else 1).val,by
          simp only [degree,hAv]
          exact (if b then (2 : Fin 3) else 1).isLt⟩
        have hport : followingPort c v corner = if b then 2 else 1 := Fin.ext rfl
        have hLam := following_lambda c hc ⟨v,corner⟩
        change vertexLambdas c v (followingPort c v corner) =
          Real.exp (followingLabel c ⟨v,corner⟩ / 2) at hLam
        rw [hport] at hLam
        have hfollow : followingLabel c ⟨v,corner⟩ = z.2+r.2 := by
          rw [followingLabel,hAv,hport,hLv,hinc]
          cases b <;> norm_num [outgoingIncrement]
        rw [hfollow] at hLam
        rw [vertexLambdas_zero]
        exact hLam.trans (congrArg (fun x : ℝ => Real.exp (x/2)) hLw.symm)

theorem actual_Paired_lambda (c : Code) (hc : ValidCode c)
    (v : Vertex c) (j : Fin 3) (w : Vertex c) (k : Fin 3) (he : Paired c v j w k) :
    vertexLambdas c v j = vertexLambdas c w k := by
  rcases he with he | he
  · exact actual_AdjacentSides_lambda c hc v j w k he
  · exact (actual_AdjacentSides_lambda c hc w k v j he).symm

end WP.V5.Brownian.BC.CyclicReroot
