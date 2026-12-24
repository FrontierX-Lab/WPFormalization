import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourCornerOrbits

/-! For an actual tree successor map, each vertex rotation follows
its original ordered corner cycle through all the attached darts. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)

private theorem blockRotation_iterate_index {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (i : I) (k : ℕ) (hk : k < extra i + 1) :
    ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[k]) ⟨i, 0⟩ =
      ⟨i, ⟨k, hk⟩⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k < extra i + 1 := by omega
      have hInner : k < extra i := by omega
      rw [Function.iterate_succ_apply', ih hk']
      exact blockRotation_apply_inner turn extra i ⟨k, hk'⟩ hInner

private theorem blockRotation_iterate_to_next_head {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (i : I) (j : Fin (extra i + 1)) :
    ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[extra i + 1 - j.val])
      ⟨i, j⟩ = ⟨turn i, 0⟩ := by
  have hstart := blockRotation_iterate_index turn extra i j.val j.isLt
  have hsum : extra i + 1 - j.val + j.val = extra i + 1 := by have := j.isLt; omega
  rw [← hstart, ← Function.iterate_add_apply, hsum, Function.iterate_succ_apply']
  rw [blockRotation_iterate_index turn extra i (extra i) (by omega)]
  exact blockRotation_apply_last turn extra i

private theorem blockRotation_iterate_between_heads {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (i : I) (m : ℕ) :
    ∃ k, ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[k]) ⟨i, 0⟩ =
      ⟨((turn : I → I)^[m]) i, 0⟩ := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      let j := ((turn : I → I)^[m]) i
      refine ⟨(extra j + 1 - ((0 : Fin (extra j + 1))).val) + k, ?_⟩
      rw [Function.iterate_add_apply, hk, Function.iterate_succ_apply']
      exact blockRotation_iterate_to_next_head turn extra j 0

private theorem blockRotation_reaches_every_index {I : Type*} (turn : Equiv.Perm I)
    (extra : I → ℕ) (h : ∀ a b : I, ∃ k, ((turn : I → I)^[k]) a = b)
    (a b : Σ i, Fin (extra i + 1)) :
    ∃ k, ((blockRotation turn extra : (Σ i, Fin (extra i + 1)) → _)^[k]) a = b := by
  rcases a with ⟨i, r⟩
  rcases b with ⟨j, s⟩
  obtain ⟨m, hm⟩ := h (turn i) j
  obtain ⟨k, hk⟩ := blockRotation_iterate_between_heads turn extra (turn i) m
  refine ⟨s.val + (k + (extra i + 1 - r.val)), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply,
    blockRotation_iterate_to_next_head, hk, hm]
  exact blockRotation_iterate_index turn extra j s.val s.isLt

private theorem finRotate_reaches_every_index {m : ℕ} (i j : Fin m) :
    ∃ k, ((finRotate m : Fin m → Fin m)^[k]) i = j := by
  by_cases hm : 2 ≤ m
  · have hs (k : Fin m) : k ∈ (finRotate m).support := by
      rw [support_finRotate_of_le hm]
      exact Finset.mem_univ k
    have hc := (isCycle_finRotate_of_le hm).sameCycle
      (Equiv.Perm.mem_support.mp (hs i)) (Equiv.Perm.mem_support.mp (hs j))
    simpa only [Equiv.Perm.coe_pow] using hc.exists_nat_pow_eq
  · exact ⟨0,Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩

private theorem rotateVertexFiber_reaches_every_dart
    (hc : ∀ i j, c.vertex i = c.vertex j → (p.cornerTurn c).SameCycle i j)
    (v : Option V) :
    ∀ d e : c.IncidentDart v, ∃ k,
      ((c.rotateVertexFiber p v : c.IncidentDart v → _)^[k]) d = e := by
  cases v with
  | none =>
      intro d e
      let index := c.distinguishedIndex.symm
      let turn : c.IncidentDart none → c.IncidentDart none := c.rotateVertexFiber p none
      have hs : Function.Semiconj index turn (finRotate _) := by
        intro x
        change c.distinguishedIndex.symm (c.distinguishedIndex (finRotate _ (index x))) = _
        rw [Equiv.symm_apply_apply]
      obtain ⟨k, hk⟩ := finRotate_reaches_every_index (index d) (index e)
      exact ⟨k, index.injective ((hs.iterate_right k d).trans hk)⟩
  | some v =>
      intro d e
      let original := p.turnAtVertex c v
      have ha : ∀ a b, ∃ k, ((original : {i // c.vertex i = v} → _)^[k]) a = b := by
        intro a b
        have hs : Function.Semiconj Subtype.val original (p.cornerTurn c) := fun _ => rfl
        obtain ⟨k,hk⟩ := (hc a.val b.val (a.property.trans b.property.symm)).exists_nat_pow_eq
        have hIter : (((p.cornerTurn c) : Fin n → Fin n)^[k]) a.val = b.val := by
          simpa only [Equiv.Perm.coe_pow] using hk
        exact ⟨k, Subtype.ext ((hs.iterate_right k a).trans hIter)⟩
      let index := c.realVertexIndices v
      let turn : c.IncidentDart (some v) → c.IncidentDart (some v) := c.rotateVertexFiber p (some v)
      have hs : Function.Semiconj index turn (blockRotation original (fun i => c.incomingCount i.val)) :=
        c.rotateVertexFiber_realIndices p v
      obtain ⟨k, hk⟩ := blockRotation_reaches_every_index original (fun i => c.incomingCount i.val)
        ha (index d) (index e)
      exact ⟨k, index.injective ((hs.iterate_right k d).trans hk)⟩

/-- In the tree successor map the actual endpoint fibers are exactly
the vertex rotation orbits, including the added distinguished vertex. -/
theorem vertexRotation_orbit_iff_dartVertex (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (d e : Dart n) :
    (∃ k, ((c.vertexRotation p : Dart n → _)^[k]) d = e) ↔ c.dartVertex d = c.dartVertex e := by
  let rotate : Dart n → _ := c.vertexRotation p
  constructor
  · rintro ⟨k,rfl⟩
    symm
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',c.vertexRotation_preserves_vertex,ih]
  · intro hv
    let v := c.dartVertex d
    let a : c.IncidentDart v := ⟨d,rfl⟩
    let b : c.IncidentDart v := ⟨e,hv.symm⟩
    have hs : Function.Semiconj Subtype.val (c.rotateVertexFiber p v) rotate :=
      fun x => (c.vertexRotation_apply_of_fiber p x).symm
    have hc i j := (c.cornerTurn_sameCycle_iff_vertex p m hN hV i j).mpr
    obtain ⟨k,hk⟩ := rotateVertexFiber_reaches_every_dart c p hc v a b
    exact ⟨k,((hs.iterate_right k a).symm).trans (congrArg Subtype.val hk)⟩

theorem vertexRotation_sameCycle_iff_dartVertex (m : ℕ)
    (hN : n = 2*m) (hV : Nat.card V = m+1) (d e : Dart n) :
    (c.vertexRotation p).SameCycle d e ↔ c.dartVertex d = c.dartVertex e := by
  rw [←c.vertexRotation_orbit_iff_dartVertex p m hN hV]
  constructor
  · intro h
    simpa only [Equiv.Perm.coe_pow] using h.exists_nat_pow_eq
  · rintro ⟨k,hk⟩
    exact ⟨(k : ℤ),by simpa only [zpow_natCast,Equiv.Perm.coe_pow] using hk⟩

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
