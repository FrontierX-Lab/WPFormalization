import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCutTraceCongruence
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphPeripherals
import Papers.WP.Proof.Local.SupportConjugation.Axes

/-! Original deck translates put the supplied physical cuts on the
placed graph and recover its exact based peripheral marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CutTree WP.V5.GenuineChildCut GraphSeam

/-- Move each lift of the original cut onto the supplied placed graph.
The cut stays simple, its projected traces and periods stay exact, and
the same based surface has the placed peripheral generators. -/
theorem original_graph_anchor_from_actual_deck_translates
    {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
    {R : Fin D.components → CofiniteSurfaceGroup}
    {peripheral : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
    {ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c)}
    {τ : Fin r → ℝ} (F : ReferencePantsGraphFrames D x peripheral ρ τ)
    (q : Fin D.components → PSL2) (Γ : SurfaceGroup) (a : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = generated (F.nativeAlgebra q))
    (hPaths : ∀ c d, ∃ w : Word (F.nativeAlgebra q) c d, w.eval = 1)
    (root : Fin D.components) (hs : IsSimpleCut Γ a)
    (hLift : ∀ e, ∃ g : Deck Γ, F.placedAxis q (e, 1) =
      (fun z : ℍ => (g : PSL2) • z) '' range (a e).axis) :
    ∃ (b : Fin r → PSLAxis Γ) (P : PeripheralSystem Γ n),
      IsSimpleCut Γ b ∧
      (∀ e, range (b e).axis = F.placedAxis q (e, 1) ∧
        pslAxisTrace Γ (b e) = pslAxisTrace Γ (a e) ∧ (b e).period = (a e).period) ∧
      ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j := by
  choose g hg using hLift
  let b (e : Fin r) := WP.V5.Local.SupportConjugation.conjugateAxis Γ (g e) (a e)
  have hbRange (e : Fin r) :
      range (b e).axis = (fun z : ℍ => (g e : PSL2) • z) '' range (a e).axis :=
    range_comp (fun z : ℍ => (g e : PSL2) • z) (a e).axis
  have hAxis (e : Fin r) : range (b e).axis = F.placedAxis q (e, 1) :=
    (hbRange e).trans (hg e).symm
  have hTrace (e : Fin r) : pslAxisTrace Γ (b e) = pslAxisTrace Γ (a e) :=
    (original_cut_trace_from_deck_translate Γ (a e) (b e) (g e) (hbRange e).symm).symm
  have hParam (e : Fin r) (t : ℝ) :
      projection Γ ((b e).axis t) = projection Γ ((a e).axis t) :=
    projection_smul Γ (g e) ((a e).axis t)
  have hSimple : IsSimpleCut Γ b := by
    refine ⟨fun e u hu v hv huv => hs.1 e hu hv ?_, fun i j hij => ?_⟩
    · simpa only [hParam] using huv
    · rw [hTrace i, hTrace j]
      exact hs.2 i j hij
  have hOther (e : Fin r) :
      projection Γ '' F.placedAxis q (e, 0) = pslAxisTrace Γ (b e) := by
    rw [F.projected_placed_axis_sides_eq q Γ hDeck e, ← hAxis e]
    rfl
  have hAxes := F.downstairsCut_eq_projectedSideAxes q Γ b hAxis hOther
  obtain ⟨P, hP⟩ := F.exists_original_parent_peripheral_system_of_child_atlas
    q Γ b hDeck hPaths hAxes (actual_childCuffAtlas (ρ := ρ)) root hSimple
  exact ⟨b, P, hSimple, fun e => ⟨hAxis e, hTrace e, rfl⟩, hP⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
