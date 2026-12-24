import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualFieldConstantsConnected


/-! Stability under attachment in arbitrary genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {g d m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open TopologicalSpace

variable {p : X ⟶ Spec (CommRingCat.of K)}
    {a : Spec (CommRingCat.of K) ⟶ X} {b : Spec (CommRingCat.of K) ⟶ Y}
    {i : X ⟶ Z} {j : Y ⟶ Z} [IsClosedImmersion i] [IsClosedImmersion j]

/-- A closed subset of a connected proper curve containing every point other
than a specified section must contain that section as well. -/
theorem closed_at_section (h : PrestableFieldFibre p g)
    (ha : a ≫ p = 𝟙 _) {W : Set X} (hw : IsClosed W)
    (hc : ∀ x : X, x ∉ W → x ∈ Set.range a) : W = Set.univ := by
  let : Nonempty ↥X := ⟨a (IsLocalRing.closedPoint K)⟩
  let : ConnectedSpace ↥X :=
    actualFieldScheme_connected_of_groundConstants_surjective p h.constants.surjective
  let : IsProper p := h.proper
  let : IsClosedImmersion a := isClosedImmersion_of_comp_eq_id p a ha
  by_contra hne
  obtain ⟨x,hx⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨t,ht⟩ := hc x hx
  have he : Wᶜ = Set.range a := by
    refine Set.Subset.antisymm (fun y hy => hc y hy) ?_
    rintro _ ⟨s,rfl⟩
    rw [Subsingleton.elim s t,ht]
    exact hx
  have ho : IsOpen W := isClosed_compl_iff.mp (he.symm ▸ a.isClosedEmbedding.isClosed_range)
  have hzero := (isClopen_iff.mp ⟨hw,ho⟩).resolve_right hne
  have hsingle (y : X) : y = x := by
    obtain ⟨s,hs⟩ := hc y (by simp [hzero])
    exact hs.symm.trans ((congrArg a (Subsingleton.elim s t)).trans ht)
  let : Subsingleton ↥X := ⟨fun y z => (hsingle y).trans (hsingle z).symm⟩
  have h₀ := topologicalKrullDim_zero_of_discreteTopology ↥X
  rw [h.dimension] at h₀
  norm_num at h₀

/-- The component indices contained in the image of a side of an attachment. -/
def indices (i : X ⟶ Z) : Set (IrreducibleComponent Z) :=
  {D | D.val ⊆ Set.range i}

/-- The image of one side is determined by the components it contains.
Only the gluing point could lie outside them, and that point is not isolated. -/
theorem range_of_indices (h : PrestableFieldFibre p g) (ha : a ≫ p = 𝟙 _)
    (hs : IsPullback a b i j) (hc : Set.range i ∪ Set.range j = Set.univ)
    (u : X ⟶ Z) [IsClosedImmersion u] (hu : indices i ⊆ indices u) :
    Set.range i ⊆ Set.range u := by
  have he : i ⁻¹' Set.range u = Set.univ := by
    apply closed_at_section h ha (u.isClosedEmbedding.isClosed_range.preimage i.continuous)
    intro x hx
    let D : IrreducibleComponent Z :=
      ⟨irreducibleComponent (i x),irreducibleComponent_mem_irreducibleComponents _⟩
    have hd : i x ∈ D.val := mem_irreducibleComponent
    have hm : D.val ⊆ Set.range i ∨ D.val ⊆ Set.range j :=
      isPreirreducible_iff_isClosed_union_isClosed.mp D.property.1.2 _ _
        i.isClosedEmbedding.isClosed_range j.isClosedEmbedding.isClosed_range
        (by rw [hc]; exact Set.subset_univ _)
    have hj := hm.resolve_left fun h => hx (hu (show D ∈ indices i from h) hd)
    obtain ⟨y,hy⟩ := hj hd
    obtain ⟨t,ht,_⟩ := Scheme.exists_preimage_of_isPullback hs x y hy.symm
    exact ⟨t,ht⟩
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ i ⁻¹' Set.range u from he.symm.le (Set.mem_univ _))

omit [IsClosedImmersion i] [IsClosedImmersion j] in
theorem cover_iso (hc : Set.range i ∪ Set.range j = Set.univ) (e : Z ≅ Z) :
    Set.range (i ≫ e.hom) ∪ Set.range (j ≫ e.hom) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨w,rfl⟩ := e.hom.surjective z
  rcases hc.symm.le (Set.mem_univ w) with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · exact Or.inl ⟨x,rfl⟩
  exact Or.inr ⟨y,rfl⟩

omit [IsClosedImmersion i] [IsClosedImmersion j] in
theorem pullback_iso (hs : IsPullback a b i j) (e : Z ≅ Z) :
    IsPullback a b (i ≫ e.hom) (j ≫ e.hom) := by
  exact hs.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    (by simp) (by simp) (by simp) (by simp)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
