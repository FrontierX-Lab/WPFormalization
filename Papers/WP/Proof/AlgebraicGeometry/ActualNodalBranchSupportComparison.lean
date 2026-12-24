import Papers.WP.Proof.AlgebraicGeometry.ActualOpenMapComponentReadout

/-! Support comparison for two original components on a common open
chart with two model branches. -/

noncomputable section
set_option autoImplicit false

open TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [NoetherianSpace A] [QuasiSober B] [QuasiSober C]

private abbrev otherComponents (Z : Set B) : Set B :=
  {b | ∃ V ∈ irreducibleComponents B, V ≠ Z ∧ b ∈ V}

private abbrev componentsThrough (a : A) : Set (Set A) :=
  {W | W ∈ irreducibleComponents A ∧ a ∈ W}

private def componentNeighbourhood (a : A) : Set A :=
  (⋃₀ (irreducibleComponents A \ componentsThrough a))ᶜ

private theorem componentNeighbourhood_open (a : A) : IsOpen (componentNeighbourhood a) := by
  have h : IsClosed (⋃₀ (irreducibleComponents A \ componentsThrough a)) := by
    rw [Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  exact h.isOpen_compl

omit [NoetherianSpace A] in
private theorem mem_componentNeighbourhood (a : A) : a ∈ componentNeighbourhood a :=
  fun ⟨_, hW, h⟩ => hW.2 ⟨hW.1, h⟩

omit [NoetherianSpace A] in
private theorem through_of_meets_neighbourhood {a y : A} (hy : y ∈ componentNeighbourhood a)
    {W : Set A} (hW : W ∈ irreducibleComponents A) (hyW : y ∈ W) : W ∈ componentsThrough a := by
  by_contra h
  exact hy ⟨W, ⟨hW, h⟩, hyW⟩

variable (f : A → B) (g : A → C) (a : A)
    (hf : Continuous f) (hfOpen : IsOpenMap f) (hg : Continuous g) (hgOpen : IsOpenMap g)

private abbrev uniqueBranch (L : Set C) : Prop :=
  ∀ W ∈ componentsThrough a, ∀ V ∈ componentsThrough a,
    W ⊆ g ⁻¹' L → V ⊆ g ⁻¹' L → W = V

include hf hfOpen hg hgOpen in
private theorem compareOrientedComponentSupports (Z Z' : Set B) (L R : Set C)
    (hL : L ∈ irreducibleComponents C) (hR : R ∈ irreducibleComponents C)
    (hLR : L ∪ R = Set.univ) (hZZ : Z' ≠ Z)
    (uniqL : uniqueBranch g a L) (uniqR : uniqueBranch g a R)
    (W₁ W₂ : Set A) (h₁ : W₁ ∈ componentsThrough a) (h₂ : W₂ ∈ componentsThrough a)
    (fp₁ : closure (f '' W₁) = Z) (fp₂ : closure (f '' W₂) = Z')
    (gp₁ : W₁ ⊆ g ⁻¹' L) (gp₂ : W₂ ⊆ g ⁻¹' R)
    (r₁ : Z ∈ irreducibleComponents B) (r₂ : Z' ∈ irreducibleComponents B) :
    (componentNeighbourhood a ∩ f ⁻¹' Z = componentNeighbourhood a ∩ g ⁻¹' L) ∧
      (componentNeighbourhood a ∩ f ⁻¹' otherComponents Z =
        componentNeighbourhood a ∩ g ⁻¹' R) := by
  let U := componentNeighbourhood a
  have classify (W : Set A) (hW : W ∈ componentsThrough a) : W = W₁ ∨ W = W₂ := by
    have hCover : W ⊆ (g ⁻¹' L) ∪ (g ⁻¹' R) := by
      rw [← Set.preimage_union, hLR, Set.preimage_univ]
      exact Set.subset_univ _
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hW.1.1.2 _ _
      ((isClosed_of_mem_irreducibleComponents L hL).preimage hg)
      ((isClosed_of_mem_irreducibleComponents R hR).preimage hg) hCover with h | h
    · exact Or.inl (uniqL W hW W₁ h₁ h gp₁)
    · exact Or.inr (uniqR W hW W₂ h₂ h gp₂)
  have hSide (T : Set C) (hT : T ∈ irreducibleComponents C) (uniq : uniqueBranch g a T)
      (W : Set A) (hW : W ∈ componentsThrough a) (hTW : W ⊆ g ⁻¹' T) :
      U ∩ g ⁻¹' T = U ∩ W := by
    apply Set.Subset.antisymm _ (Set.inter_subset_inter_right U hTW)
    rintro y ⟨hy, hyT⟩
    obtain ⟨V, hV, hyV, e⟩ := exists_component_subset_preimage_of_openMap g hg hgOpen T hT y hyT
    have hSub : V ⊆ g ⁻¹' T := Set.image_subset_iff.mp (subset_closure.trans_eq e)
    exact ⟨hy, uniq V (through_of_meets_neighbourhood hy hV hyV) W hW hSub hTW ▸ hyV⟩
  have hZSide : U ∩ f ⁻¹' Z = U ∩ W₁ := by
    apply Set.Subset.antisymm _ (Set.inter_subset_inter_right U
      (Set.image_subset_iff.mp (subset_closure.trans_eq fp₁)))
    rintro y ⟨hy, hyZ⟩
    obtain ⟨V, hV, hyV, e⟩ := exists_component_subset_preimage_of_openMap f hf hfOpen Z r₁ y hyZ
    rcases classify V (through_of_meets_neighbourhood hy hV hyV) with rfl | rfl
    · exact ⟨hy, hyV⟩
    · exact (hZZ (fp₂.symm.trans e)).elim
  have hOtherSide : U ∩ f ⁻¹' otherComponents Z = U ∩ W₂ := by
    apply Set.Subset.antisymm _ _
    · rintro y ⟨hy, V, hV, hne, hyV⟩
      obtain ⟨W, hW, hyW, e⟩ := exists_component_subset_preimage_of_openMap f hf hfOpen V hV y hyV
      rcases classify W (through_of_meets_neighbourhood hy hW hyW) with rfl | rfl
      · exact (hne (e.symm.trans fp₁)).elim
      · exact ⟨hy, hyW⟩
    · rintro y ⟨hy, hyW₂⟩
      exact ⟨hy, Z', r₂, hZZ, Set.image_subset_iff.mp (subset_closure.trans_eq fp₂) hyW₂⟩
  exact ⟨hZSide.trans (hSide L hL uniqL W₁ h₁ gp₁).symm,
    hOtherSide.trans (hSide R hR uniqR W₂ h₂ gp₂).symm⟩

include hf hfOpen hg hgOpen in
/-- Near a point lying over two original components, the two actual
closed supports are the two model branch supports, in one of the orders. -/
theorem exists_nodalBranchSupportComparison (Z : Set B) (L R : Set C)
    (hZ : Z ∈ irreducibleComponents B) (hZ₁ : f a ∈ Z) (hZ₂ : f a ∈ otherComponents Z)
    (hL : L ∈ irreducibleComponents C) (hR : R ∈ irreducibleComponents C) (hLR : L ∪ R = Set.univ)
    (uniqL : uniqueBranch g a L) (uniqR : uniqueBranch g a R) :
    ∃ U : Set A, IsOpen U ∧ a ∈ U ∧
      (((U ∩ f ⁻¹' Z = U ∩ g ⁻¹' L) ∧
        (U ∩ f ⁻¹' otherComponents Z = U ∩ g ⁻¹' R)) ∨
      ((U ∩ f ⁻¹' Z = U ∩ g ⁻¹' R) ∧
        (U ∩ f ⁻¹' otherComponents Z = U ∩ g ⁻¹' L))) := by
  obtain ⟨Z', hZ', hne, hZ'ₐ⟩ := hZ₂
  obtain ⟨W₁, h₁, ha₁, fp₁⟩ := exists_component_subset_preimage_of_openMap f hf hfOpen Z hZ a hZ₁
  obtain ⟨W₂, h₂, ha₂, fp₂⟩ :=
    exists_component_subset_preimage_of_openMap f hf hfOpen Z' hZ' a hZ'ₐ
  have both (W : Set A) (hW : W ∈ irreducibleComponents A) : W ⊆ g ⁻¹' L ∨ W ⊆ g ⁻¹' R := by
    apply isPreirreducible_iff_isClosed_union_isClosed.mp hW.1.2 _ _
      ((isClosed_of_mem_irreducibleComponents L hL).preimage hg)
      ((isClosed_of_mem_irreducibleComponents R hR).preimage hg)
    rw [← Set.preimage_union, hLR, Set.preimage_univ]
    exact Set.subset_univ _
  have hWne : W₁ ≠ W₂ := fun e =>
    hne (fp₂.symm.trans ((congrArg (fun W => closure (f '' W)) e.symm).trans fp₁))
  refine ⟨componentNeighbourhood a, componentNeighbourhood_open a, mem_componentNeighbourhood a, ?_⟩
  rcases both W₁ h₁ with h₁L | h₁R <;> rcases both W₂ h₂ with h₂L | h₂R
  · exact (hWne (uniqL W₁ ⟨h₁, ha₁⟩ W₂ ⟨h₂, ha₂⟩ h₁L h₂L)).elim
  · exact Or.inl (compareOrientedComponentSupports f g a hf hfOpen hg hgOpen Z Z' L R
      hL hR hLR hne uniqL uniqR W₁ W₂ ⟨h₁, ha₁⟩ ⟨h₂, ha₂⟩ fp₁ fp₂ h₁L h₂R hZ hZ')
  · exact Or.inr (compareOrientedComponentSupports f g a hf hfOpen hg hgOpen Z Z' R L
      hR hL (by rw [Set.union_comm]; exact hLR) hne uniqR uniqL W₁ W₂ ⟨h₁, ha₁⟩ ⟨h₂, ha₂⟩
      fp₁ fp₂ h₁R h₂L hZ hZ')
  · exact (hWne (uniqR W₁ ⟨h₁, ha₁⟩ W₂ ⟨h₂, ha₂⟩ h₁R h₂R)).elim

end WP.AlgebraicGeometry.MarkedCurves
