import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitChoose

/-! For a suffix start, reverse the time parametrization while preserving the child orientation. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}
variable {q : Forest} {H Q : ℕ} {d D : ℤ}

theorem ReverseTree.oriented (g : ReverseTree H Q B D q)
    (ht : Tracks C A (sites q d)) (hu : Reads C A (sites q d))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hQ : 2 * Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel q d - 1 + Q) l)
    (hr : Landing C (A + 2 * q.numNodes) (floorLabel q d - 1 + Q) r)
    (hp : LowCrossing C E (s 0) (t P) P low high s t)
    (hh : high ≤ floorLabel q d - 1 + H) (hx : floorLabel q d < d)
    (h₁ : if right then A + 2 * q.numNodes ≤ s 0 else s 0 ≤ A)
    (h₂ : if right then t P ≤ A else A + 2 * q.numNodes ≤ t P)
    (hs : ∀ j ≤ P, (if right then A + 2 * q.numNodes ≤ t j else t j ≤ A) →
      floorLabel q d - 1 + 2 * Q ≤ C.label (C.corner (t j)))
    (hb : ProtectedSlot A (2 * q.numNodes) P s t) :
    Via C (s 0) (if right then r else l) (s P) (P + B) := by
  cases right
  · exact g.via_side (right := false) ht hu hc hq hQ hd hl hr
      ⟨h₁, h₂, hp.2.2⟩ hh hx
      (fun j hj ht => by have := hs j hj ht; omega) hb
  let s' (j : ℕ) := t (P - j)
  let t' (j : ℕ) := s (P - j)
  have hp' : LowCrossing C E A (A + 2 * q.numNodes) P low high s' t' := by
    refine ⟨by unfold s'; rw [Nat.sub_zero]; exact h₂,
      by unfold t'; rw [Nat.sub_self]; exact h₁, ?_, ?_⟩
    · intro j _
      obtain ⟨h₁, h₂, he, hd'⟩ := hp.2.2.1 (P - j) (by omega)
      rw [he] at hd'
      exact ⟨h₂, h₁, he.symm, hd'⟩
    intro j hj
    have hstep := hp.2.2.2 (P - (j + 1)) (by omega)
    rw [show P - (j + 1) + 1 = P - j by omega] at hstep
    exact hstep.symm
  have hs' : HighSide C true A (A + 2 * q.numNodes) Q P (floorLabel q d) s' t' :=
    fun j _ hj => hs (P - j) (by omega) hj
  have hb' : ProtectedSlot A (2 * q.numNodes) P s' t' := by
    intro j _
    obtain ⟨h₁, h₂⟩ := hb (P - j) (by omega)
    exact ⟨h₁.symm, h₂.symm⟩
  have he := g.via_side ht hu hc hq hQ hd hl hr hp' hh hx hs' hb'
  unfold Via s' at he
  rw [Nat.sub_zero, Nat.sub_self, ← (hp.2.2.1 P le_rfl).2.2.1,
    ← (hp.2.2.1 0 (Nat.zero_le P)).2.2.1, SimpleGraph.dist_comm,
    SimpleGraph.dist_comm (v := some (C.corner (s 0))), add_comm] at he
  exact he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
