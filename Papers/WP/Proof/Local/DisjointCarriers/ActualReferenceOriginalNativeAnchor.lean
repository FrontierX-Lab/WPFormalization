import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceOriginalCuffWords
import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceOriginalGraphAnchor

/-! Anchor an original ordered cut on the actual inverse sewing using the
original, unoriented based primitive words and the exact cusp scalars. -/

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

/-- The native ordered representatives give the same exact anchored
peripherals and the literal primitive words of the supplied cut. -/
theorem original_graph_anchor_from_ordered_native_cut
    {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
    {R : Fin D.components → CofiniteSurfaceGroup}
    {peripheral : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
    {ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c)}
    {τ : Fin r → ℝ} (F : ReferencePantsGraphFrames D x peripheral ρ τ)
    (q : Fin D.components → PSL2) (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (a : Fin r → PSLAxis Γ)
    (hDeck : Deck Γ = generated (F.nativeAlgebra q))
    (hPaths : ∀ c d, ∃ w : Word (F.nativeAlgebra q) c d, w.eval = 1)
    (root : Fin D.components) (hs : IsSimpleCut Γ a)
    (hLift : ∀ e, ∃ g : Deck Γ, F.placedAxis q (e, 1) =
      (fun z : ℍ => (g : PSL2) • z) '' range
        (nativeReferencePSLAxis Γ l (prescribedNativeTuple Γ l a e)).axis) :
    ∃ (b : Fin r → PSLAxis Γ) (P : PeripheralSystem Γ n),
      IsSimpleCut Γ b ∧
      (∀ e, range (b e).axis = F.placedAxis q (e, 1) ∧
        pslAxisTrace Γ (b e) = pslAxisTrace Γ (a e) ∧ (b e).period = (a e).period) ∧
      (∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j) ∧
      ∀ e, ∃ d : Deck Γ,
        let v := D.edgeVertex (e, 1)
        let word := q v * prescribedReferenceCuffDeck D x peripheral ρ e 1 * (q v)⁻¹
        ((a e).deck : PSL2) = (d : PSL2) * word * (d : PSL2)⁻¹ ∨
          ((a e).deck : PSL2) = (d : PSL2) * word⁻¹ * (d : PSL2)⁻¹ := by
  choose g hg using hLift
  have ha (e : Fin r) : ∃ d : Deck Γ, F.placedAxis q (e, 1) =
      (fun z : ℍ => (d : PSL2) • z) '' range (a e).axis := by
    obtain ⟨k, hk⟩ := original_prescribed_native_reference_waist_lift Γ l a e
    refine ⟨g e * k, ?_⟩
    rw [hg e, hk, image_image]
    exact image_congr fun z _ => (mul_smul (g e : PSL2) (k : PSL2) z).symm
  obtain ⟨b, P, hSimple, hCut, hP⟩ :=
    F.original_graph_anchor_from_actual_deck_translates q Γ a hDeck hPaths root hs ha
  refine ⟨b, P, hSimple, hCut, hP, fun e => ?_⟩
  obtain ⟨d, hd | hd⟩ := original_ordered_reference_words_of_actual_native_sewing
    F q Γ l a hDeck hPaths e (g e) (hg e)
  · refine ⟨d⁻¹, Or.inl ?_⟩
    rw [hd, Subgroup.coe_inv]
    group
  · refine ⟨d⁻¹, Or.inr ?_⟩
    rw [hd, Subgroup.coe_inv]
    group

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
