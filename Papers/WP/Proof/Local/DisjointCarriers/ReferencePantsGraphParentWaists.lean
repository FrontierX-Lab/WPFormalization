import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphWaists

/-! A single prescribed graph placement realizes the full cofinite core
and every specified disjoint native waist. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {peripheral : ∀ c, FN.PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}

/-- Any fixed continuous seam development satisfying the original tree
relations gives the actual cofinite parent with its exact named waists. -/
theorem ReferencePantsGraphFrames.actual_cofinite_parent_and_waists
    (F : ReferencePantsGraphFrames D x peripheral ρ τ)
    (q : Fin D.components → PSL2) (hAtlas : ReferencePantsGraphFrames.ChildCuffAtlas ρ)
    (root : Fin D.components) (hRoot : q root = 1)
    (hPaths : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) :
  ∃ Γ : CofiniteSurfaceGroup,
    Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q) ∧
    coreDomain (Deck Γ.val) = univ ∧
    (∀ z : ℍ, ∃ (c : Fin D.components) (g : Deck Γ.val) (x₀ : ℍ),
      x₀ ∈ coreDomain (ρ c).val.hom.range ∧ (g : PSL2) • (q c • x₀) = z) ∧
    ∃ a : Fin r → PSLAxis Γ.val,
      (∀ e, (a e).period = x.val e ∧ range (a e).axis = F.placedAxis q (e,1) ∧
        InjOn (fun t => projection Γ.val ((a e).axis t)) (Ico 0 (a e).period) ∧
        projection Γ.val '' F.placedAxis q (e,0) = pslAxisTrace Γ.val (a e)) ∧
      Pairwise fun e f => Disjoint (pslAxisTrace Γ.val (a e)) (pslAxisTrace Γ.val (a f)) := by
  obtain ⟨Γ,hDeck,hCover,_,_⟩ := F.native_cofinite_parent_of_child_atlas q hAtlas root hRoot hPaths
  let child (c : Fin D.components) := BorderedWP.markedImage (ρ c)
  have hInc (i : Fin D.components) :
      (Deck (child i)).map (MulAut.conj (q i)).toMonoidHom ≤ Deck Γ.val := by
    rw [hDeck]
    exact fun g hg => Subgroup.subset_closure (Or.inl ⟨i,hg⟩)
  have hCore := original_coreDomain_eq_univ_of_convex_core_cover Γ.val child q hInc hCover
  obtain ⟨a,ha,hDisj⟩ := F.exists_native_waists_of_parent q Γ.val hDeck hPaths
  refine ⟨Γ,hDeck,hCore,hCover,a,?_,hDisj⟩
  intro e
  exact ⟨(ha e).1,(ha e).2.1,(ha e).2.2,
    (F.projected_placed_axis_sides_eq q Γ.val hDeck e).trans
      (congrArg (fun L : Set ℍ => projection Γ.val '' L) (ha e).2.1.symm)⟩

end WP.V5.Stage1.DisjointCarriers
