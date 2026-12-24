import Papers.WP.Proof.Local.OriginalNodeTrace

/-! Identify the indexed dart label with the trace along the corresponding physical visit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot
open Common HeadBlob VertexRoot FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

private theorem down_start (p : List Bool) (b : Bool) :
    contourVisitStart (p ++ [b], true) = some p := by
  cases p with
  | nil => rfl
  | cons a p =>
    change some (((a :: p) ++ [b]).dropLast) = some (a :: p)
    rw [List.dropLast_concat]

private theorem down_side (t : FiniteTree) (i : PhysicalContourRank t)
    (p : List Bool) (b : Bool) (hq : physicalContourVisit t i = (p ++ [b], true)) :
    (physicalContourIndexedDart t i).2 = portNumber (some b) := by
  unfold physicalContourIndexedDart
  rw [hq]
  change (match (p ++ [b]).getLast? with
    | none => (0 : Fin 3)
    | some false => 1
    | some true => 2) = _
  cases b <;> simp [portNumber]

theorem physicalDartTrace_eq_visit (t : FiniteTree) (i : PhysicalContourRank t) :
    physicalDartTrace t i =
      ((trace (.inl t) (physicalContourVisit t i).1).map Prod.snd).getD 0 := by
  have h := physicalContourVisit_valid t i
  have hv : (vertexIndexEquiv t (physicalContourIndexedDart t i).1).val =
      contourVisitStart (physicalContourVisit t i) :=
    congrArg Subtype.val ((vertexIndexEquiv t).apply_symm_apply (physicalContourStartVertex t i))
  unfold physicalDartTrace
  rcases hq : physicalContourVisit t i with ⟨p,b⟩
  rw [hq] at h hv
  cases b
  · have h0 : (physicalContourIndexedDart t i).2 = 0 := by
      rw [physicalContourIndexedDart,hq]; rfl
    rw [h0]
    change (vertexIndexEquiv t _).val = some p at hv
    cases he : (physicalContourIndexedDart t i).1 with
    | inl u => rw [he] at hv; cases hv
    | inr v =>
      rw [he] at hv
      have hp : nodeAddress t.1 v = p := Option.some.inj hv
      subst p
      have hh :=
        (trace_node_port t v none (by simpa using h)).symm
      rw [Option.toList_none,List.append_nil] at hh
      exact hh
  · cases p using List.reverseRecOn with
    | nil =>
      cases he : (physicalContourIndexedDart t i).1 with
      | inl u => rfl
      | inr v => rw [he] at hv; cases hv
    | append_singleton p b =>
      rw [down_start] at hv
      rw [down_side t i p b hq]
      cases he : (physicalContourIndexedDart t i).1 with
      | inl u => rw [he] at hv; cases hv
      | inr v =>
        rw [he] at hv
        have hp : nodeAddress t.1 v = p := Option.some.inj hv
        subst p
        exact (trace_node_port t v (some b) h).symm

end WP.V5.Brownian.BC.CyclicReroot
