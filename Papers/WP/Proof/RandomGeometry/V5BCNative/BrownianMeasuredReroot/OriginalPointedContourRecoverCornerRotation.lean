import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRecoverVisits

/-! The genuine outgoing darts inherit the original corner rotation by
taking the next decreasing dart in the successor vertex rotation. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

private theorem blockRotation_iterate_at_index {I : Type*}
    (turn : Equiv.Perm I) (extra : I → ℕ) (i : I) (k : ℕ) (hk : k < extra i + 1) :
    ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[k]) ⟨i,0⟩ =
      ⟨i,⟨k,hk⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < extra i + 1 := by omega
    have hInner : k < extra i := by omega
    rw [Function.iterate_succ_apply',ih hk']
    exact blockRotation_apply_inner turn extra i ⟨k,hk'⟩ hInner

private theorem blockRotation_iterate_next_head {I : Type*}
    (turn : Equiv.Perm I) (extra : I → ℕ) (i : I) :
    ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[extra i + 1]) ⟨i,0⟩ =
      ⟨turn i,0⟩ := by
  rw [Function.iterate_succ_apply',blockRotation_iterate_at_index turn extra i _ (by omega)]
  exact blockRotation_apply_last turn extra i

private def outgoingAt (v : V) (i : {i : Fin n // c.vertex i = v}) : c.IncidentDart (some v) :=
  c.incidentDartCornerBlockEquiv v ⟨i,.inl ()⟩

private theorem outgoingAt_val (v : V) (i : {i : Fin n // c.vertex i = v}) :
    (outgoingAt c v i).val = (i.val,false) := rfl

private theorem outgoingAt_index (v : V) (i : {i : Fin n // c.vertex i = v}) :
    c.realVertexIndices v (outgoingAt c v i) = ⟨i,0⟩ := by
  rw [outgoingAt,c.realVertexIndices_apply_block,c.cornerBlockIndex_outgoing]

private theorem incomingAt_of_nonzeroIndex (v : V)
    (a : c.IncidentDart (some v)) (i : {i : Fin n // c.vertex i = v})
    (j : Fin (c.incomingCount i.val + 1)) (hj : j.val ≠ 0)
    (he : c.realVertexIndices v a = ⟨i,j⟩) :
    a.val.2 = true := by
  revert hj he
  refine Fin.cases ?_ ?_ j
  · exact fun hz _ => (hz rfl).elim
  · intro k _ he
    let rev := (c.incomingIndex i.val).symm k
    let b := c.incidentDartCornerBlockEquiv v ⟨i,.inr rev⟩
    have hb : c.realVertexIndices v b = ⟨i,k.succ⟩ := by
      rw [c.realVertexIndices_apply_block,c.cornerBlockIndex_incoming]
      simp [rev]
    rw [(c.realVertexIndices v).injective (he.trans hb.symm)]
    rfl

/-- The next strictly later descending incidence about a vertex is
the exact original contour corner turn. All intermediate darts go up. -/
theorem vertexRotation_originalCorner_firstReturn (i : Fin n) :
    let rot : Dart n → Dart n := c.vertexRotation p
    let t := c.incomingCount i + 1
    (rot^[t]) (i,false) = (p.cornerTurn c i,false) ∧
      ∀ k, 0 < k → k < t → ¬ c.repointedDescends none ((rot^[k]) (i,false)) := by
  let v := c.vertex i
  let a : {j : Fin n // c.vertex j = v} := ⟨i,rfl⟩
  let turn := p.turnAtVertex c v
  let extra := fun j : {j : Fin n // c.vertex j = v} => c.incomingCount j.val
  let B := c.realVertexIndices v
  let R := c.rotateVertexFiber p (some v)
  let rot := c.vertexRotation p
  let d := outgoingAt c v a
  let e := outgoingAt c v (turn a)
  have hB : Function.Semiconj B R (blockRotation turn extra) :=
    c.rotateVertexFiber_realIndices p v
  have hD : Function.Semiconj Subtype.val R rot := fun x =>
    (c.vertexRotation_apply_of_fiber p x).symm
  have hd : B d = ⟨a,0⟩ := outgoingAt_index c v a
  have he : B e = ⟨turn a,0⟩ := outgoingAt_index c v (turn a)
  change ((rot : Dart n → Dart n)^[extra a+1]) (i,false) = (p.cornerTurn c i,false) ∧
    ∀ k, 0 < k → k < extra a+1 → ¬ c.repointedDescends none (((rot : Dart n → Dart n)^[k]) (i,false))
  constructor
  · have h : B (((R : c.IncidentDart (some v) → _)^[extra a+1]) d) = B e := by
      rw [hB.iterate_right,hd,he]
      exact blockRotation_iterate_next_head turn extra a
    have hv := congrArg Subtype.val (B.injective h)
    exact ((hD.iterate_right (extra a+1) d).symm).trans hv
  · intro k hk hkt hR
    let f := ((R : c.IncidentDart (some v) → _)^[k]) d
    have hin : B f = ⟨a,⟨k,hkt⟩⟩ := by
      change B (((R : c.IncidentDart (some v) → _)^[k]) d) = _
      rw [hB.iterate_right,hd]
      exact blockRotation_iterate_at_index turn extra a k hkt
    have hUp : f.val.2 = true := incomingAt_of_nonzeroIndex c v f a ⟨k,hkt⟩
      (Nat.ne_of_gt hk) hin
    change c.repointedDescends none (((rot : Dart n → Dart n)^[k]) d.val) at hR
    rw [← hD.iterate_right k d] at hR
    have hFalse := (c.repointedDescends_original_iff f.val).mp hR
    exact Bool.noConfusion (hUp.symm.trans hFalse)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
