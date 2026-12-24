import Papers.WP.Proof.Local.OriginalPortLaw

/-! Read a dart label by following the physical address, including its outgoing side. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot
open Common HeadBlob VertexRoot FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

def portNumber : Option Bool → Fin 3
  | none => 0
  | some b => if b then 2 else 1

theorem traceFrom_node_port (s : Shape) (x : Coordinates s) (v : NodeIndex s)
    (c : Code) (L : ℝ) (b : Option Bool) (z : TraceState × ℝ)
    (h : traceFrom c (.finite (decode s x), L) (nodeAddress s v ++ b.toList) = some z) :
    z.2 = L + nodePortTrace s x v (portNumber b) := by
  induction s generalizing L with
  | nil =>
    rcases b with _ | b
    · change some (_,L) = some z at h
      rw [← Option.some.inj h]
      exact (add_zero L).symm
    · change (none : Option (TraceState × ℝ)) = some z at h
      contradiction
  | node u l r hl hr =>
    cases u
    let ab := firstAngles l r x
    rcases v with _ | (v | v)
    · rcases b with _ | (_ | _)
      · change some (_,L) = some z at h
        rw [← Option.some.inj h]
        exact (add_zero L).symm
      · change some (_,L + leftLabelIncrement ab.1 ab.2) = some z at h
        rw [← Option.some.inj h]
        rfl
      · change some (_,L + rightLabelIncrement ab.1 ab.2) = some z at h
        rw [← Option.some.inj h]
        rfl
    · change z.2 = L + (leftLabelIncrement ab.1 ab.2 +
        nodePortTrace l (leftCoordinates l r x) v (portNumber b))
      rw [← add_assoc]
      exact hl _ _ _ h
    · change z.2 = L + (rightLabelIncrement ab.1 ab.2 +
        nodePortTrace r (rightCoordinates l r x) v (portNumber b))
      rw [← add_assoc]
      exact hr _ _ _ h

theorem trace_node_port (t : FiniteTree) (v : NodeIndex t.1) (b : Option Bool)
    (h : ValidAddress (.inl t) (nodeAddress t.1 v ++ b.toList)) :
    ((trace (.inl t) (nodeAddress t.1 v ++ b.toList)).map Prod.snd).getD 0 =
      nodePortTrace t.1 t.2 v (portNumber b) := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  rw [hz]
  exact (traceFrom_node_port t.1 t.2 v (.inl t) 0 b z hz).trans (zero_add _)

end WP.V5.Brownian.BC.CyclicReroot
