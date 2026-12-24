import Papers.WP.Proof.Local.GenuineCutModuli.PlacedMixedBoundaryReadout

/-! Transport the physical placement of a marked child to the literal
surface group selected by the original cut. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel

/-- The marked deck placement retains the prescribed ambient words after
identification of the original cut surface group. -/
theorem original_marked_child_placement_of_group_eq
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {x : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P x) (σ : Representation R)
    (hρ : ρ.val = σ) {Γ C C' : SurfaceGroup} (hC : C = C')
    (hSub : Deck C ≤ Deck Γ) (q : PSL2) (J : Deck R.val ≃* Deck C')
    (w : Deck R.val → Deck Γ)
    (hRange : σ.hom.range.map (MulAut.conj q).toMonoidHom = Deck C')
    (hRaw : ∀ u, (MulAut.conj q) (σ.hom u) = (J u : PSL2))
    (hWords : ∀ u, (J u : PSL2) = (w u : PSL2)) :
    ∃ hQ : (BorderedWP.markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom = Deck C,
      ∀ u, Subgroup.inclusion hSub (placedMarkedDeckEquiv ρ C q hQ u) = w u := by
  subst C'
  have hQ : (BorderedWP.markedImage ρ).val.group.map (MulAut.conj q).toMonoidHom = Deck C := by
    change ρ.val.hom.range.map (MulAut.conj q).toMonoidHom = Deck C
    rw [hρ]
    exact hRange
  refine ⟨hQ,fun u => Subtype.ext ?_⟩
  change (placedMarkedDeckEquiv ρ C q hQ u : PSL2) = (w u : PSL2)
  rw [placedMarkedDeckEquiv_coe,hρ]
  exact (hRaw u).trans (hWords u)

end WP.V5.GenuineChildCut
