import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentDefect

/-! On an open where exactly one actual irreducible component passes,
the entire coproduct comparison is the original scheme isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [Finite (IrreducibleComponent X)]

def actualSingleComponentOpen (Z : IrreducibleComponent X) : X.Opens :=
  ⟨(⋃ W : {W : IrreducibleComponent X // W ≠ Z}, W.val.val)ᶜ,
    (isClosed_iUnion_of_finite fun (W : {W : IrreducibleComponent X // W ≠ Z}) =>
      isClosed_of_mem_irreducibleComponents W.val.val W.val.property).isOpen_compl⟩

theorem mem_actualSingleComponentOpen_iff (Z : IrreducibleComponent X) (x : ↥X) :
    x ∈ actualSingleComponentOpen Z ↔ ∀ W : IrreducibleComponent X, W ≠ Z → x ∉ W.val := by
  change x ∉ ⋃ W : {W : IrreducibleComponent X // W ≠ Z}, W.val.val ↔ _
  simp only [Set.mem_iUnion, not_exists, Subtype.forall]

omit [Finite (IrreducibleComponent X)] in
private theorem exists_irreducibleComponent_containing (x : ↥X) :
    ∃ Z : IrreducibleComponent X, x ∈ Z.val := by
  have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨Z,hZ,hxZ⟩ := hx
  exact ⟨⟨Z,hZ⟩,hxZ⟩

theorem actualSingleComponentOpen_subset (Z : IrreducibleComponent X) :
    (actualSingleComponentOpen Z : Set ↥X) ⊆ Z.val := by
  intro x hx
  obtain ⟨W,hxW⟩ := exists_irreducibleComponent_containing x
  have h : W = Z := by
    by_contra hNe
    exact (mem_actualSingleComponentOpen_iff Z x).mp hx W hNe hxW
  exact h ▸ hxW

theorem exists_actualSingleComponentOpen_of_not_mem_overlap {x : ↥X}
    (hx : x ∉ irreducibleComponentOverlap X) :
    ∃ Z : IrreducibleComponent X, x ∈ actualSingleComponentOpen Z := by
  obtain ⟨Z,hZ⟩ := exists_irreducibleComponent_containing x
  refine ⟨Z, (mem_actualSingleComponentOpen_iff Z x).mpr ?_⟩
  intro W hW hxW
  exact hx ⟨W,Z,hW,hxW,hZ⟩

variable {K : Type} [Field K] {n : ℕ}
  {q : X ⟶ Spec (CommRingCat.of K)}
  {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)} (hStable : RationalComponentStable q s)

/-- The exact map from the disjoint original components restricts to an
isomorphism over the actual one-component locus. -/
theorem actualRationalComponentCoproduct_single_isIso [IsReduced X]
    (Z : IrreducibleComponent X) :
    IsIso (actualRationalComponentCoproductMap hStable ∣_ actualSingleComponentOpen Z) := by
  let U := actualSingleComponentOpen Z
  let F := fun _ : IrreducibleComponent X => projectiveLine K
  let f := actualRationalComponentCoproductMap hStable
  let j := actualRationalComponentMap hStable Z
  let i := Sigma.ι F Z
  have hi : i ≫ f = j := actualRationalComponentCoproductMap_inclusion hStable Z
  let a := (j ⁻¹ᵁ U).ι ≫ i
  let b := (f ⁻¹ᵁ U).ι
  let : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion ((j ⁻¹ᵁ U).ι ≫ i))
  have hrange : Set.range a = Set.range b := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      have hz : f (a z) ∈ U := by
        change (i ≫ f) z.val ∈ U
        rw [hi]
        exact z.property
      exact ⟨⟨a z,hz⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨⟨W,w⟩,hw⟩ := (sigmaMk F).surjective z.val
      rw [sigmaMk_mk] at hw
      have hW : f z.val ∈ W.val := by
        rw [← hw, ← Scheme.Hom.comp_apply, actualRationalComponentCoproductMap_inclusion,
          ← actualRationalComponentMap_range hStable]
        exact ⟨w,rfl⟩
      have hWZ : W = Z := by
        by_contra hNe
        exact (mem_actualSingleComponentOpen_iff Z (f z.val)).mp z.property W hNe hW
      subst W
      have hU : j w ∈ U := by
        rw [← hi, Scheme.Hom.comp_apply, hw]
        exact z.property
      exact ⟨⟨w,hU⟩,hw⟩
  let e := IsOpenImmersion.isoOfRangeEq a b hrange
  have he : e.hom ≫ b = a := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let : IsClosedImmersion j := actualRationalComponentMap_closed hStable Z
  let : Surjective (j ∣_ U) := by
    constructor
    intro x
    obtain ⟨z,hz⟩ : x.val ∈ Set.range j := by
      rw [actualRationalComponentMap_range]
      exact actualSingleComponentOpen_subset Z x.property
    have hzU : j z ∈ U := by rw [hz]; exact x.property
    exact ⟨⟨z,hzU⟩, Subtype.ext ((morphismRestrict_base_coe j U _).trans hz)⟩
  let : IsIso (j ∣_ U) := isIso_of_isClosedImmersion_of_surjective (j ∣_ U)
  have hCompare : e.hom ≫ (f ∣_ U) = j ∣_ U := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc,morphismRestrict_ι,morphismRestrict_ι,← Category.assoc,he]
    change ((j ⁻¹ᵁ U).ι ≫ i) ≫ f = (j ⁻¹ᵁ U).ι ≫ j
    rw [Category.assoc,hi]
  have hPull : f ∣_ U = e.inv ≫ j ∣_ U := by rw [← hCompare,e.inv_hom_id_assoc]
  rw [hPull]
  infer_instance

end WP.AlgebraicGeometry.MarkedCurves
