import Papers.WP.Proof.Local.CutNielsen.Scope
import Papers.WP.Proof.Local.CutTree.Regions

/-! Switching the lifted representatives of the same physical cut does
not change its actual open chambers or exact based deck groups. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen

variable (Γ : SurfaceGroup) {m : ℕ} (A B : Fin m → PSLAxis Γ)

private def openRegion (X : Set ℍ) (c : ConnectedComponents X) : Set ℍ :=
  {z | ∃ hz : z ∈ X, ConnectedComponents.mk (⟨z,hz⟩ : X) = c}

private theorem openRegion_cast {X Y : Set ℍ} (h : X = Y) (c : ConnectedComponents X) :
    openRegion Y (Equiv.cast (congrArg (fun U : Set ℍ => ConnectedComponents U) h) c) = openRegion X c := by
  subst Y
  rfl

/-- Changing only a lift keeps the literal projected geodesic trace. -/
theorem original_cut_trace_from_deck_translate (a b : PSLAxis Γ) (d : Deck Γ)
    (h : (fun z : ℍ => (d : PSL2) • z) '' range a.axis = range b.axis) :
    pslAxisTrace Γ a = pslAxisTrace Γ b := by
  change projection Γ '' range a.axis = projection Γ '' range b.axis
  rw [←h,image_image]
  exact image_congr fun z _ => (projection_smul Γ d z).symm

/-- True region and stabilizer equivalence for any actual tuples having
the exact same original downstairs traces. -/
theorem original_cut_chambers_of_equal_traces
    (h : ∀ i, pslAxisTrace Γ (A i) = pslAxisTrace Γ (B i)) :
    ∃ E : Vertex Γ A ≃ Vertex Γ B,
      (∀ c, componentRegion Γ B (E c) = componentRegion Γ A c) ∧
      (∀ g c, E (componentAction Γ A g c) = componentAction Γ B g (E c)) ∧
      ∀ c, Deck (componentSurface Γ B (E c)) = Deck (componentSurface Γ A c) := by
  have hOpen : cutOpen Γ A = cutOpen Γ B := by
    unfold cutOpen downstairsCut
    congr 2
    exact iUnion_congr h
  let E := Equiv.cast (congrArg (fun U : Set ℍ => ConnectedComponents U) hOpen)
  have hR (c : Vertex Γ A) : componentRegion Γ B (E c) = componentRegion Γ A c := openRegion_cast hOpen c
  refine ⟨E,hR,fun g c => ?_,fun c => ?_⟩
  · apply componentRegion_injective Γ B
    rw [hR,componentRegion_move,componentRegion_move,hR]
  · have hStab : componentStabilizer Γ B (E c) = componentStabilizer Γ A c := by
      ext g
      rw [mem_componentStabilizer_iff_region,mem_componentStabilizer_iff_region,hR]
    change (componentStabilizer Γ B (E c)).map (Deck Γ).subtype =
      (componentStabilizer Γ A c).map (Deck Γ).subtype
    rw [hStab]

#print axioms original_cut_trace_from_deck_translate
#print axioms original_cut_chambers_of_equal_traces

end WP.V5.Local.CutTree
