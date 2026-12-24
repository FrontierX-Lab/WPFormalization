import Papers.WP.Proof.AlgebraicGeometry.AffineOpenSchemeGluing

/-! The affine basis gives effective gluing using actual affine refinements of overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace.Opens

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

private abbrev J (X : Scheme.{0}) := X.affineOpens
private abbrev U (i : J X) : X.Opens := i.val

variable (F : J X ⥤ Scheme.{0}) (p : F ⟶ (Functor.const (J X)).obj X)
  [∀ {i j : J X} (f : i ⟶ j), IsOpenImmersion (F.map f)]

private abbrev AffineBasisRangeCondition := ∀ {i j : J X} (f : i ⟶ j),
  (F.map f).opensRange = (p.app j) ⁻¹ᵁ U i

private theorem exists_affine_refining {x : X} (i j : J X) (hi : x ∈ U i) (hj : x ∈ U j) :
    ∃ l : J X, x ∈ U l ∧ U l ≤ U i ∧ U l ≤ U j := by
  obtain ⟨V, hV, hxV, hle⟩ := isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ U i ⊓ U j from ⟨hi, hj⟩)
  exact ⟨⟨V, hV⟩, hxV, hle.trans inf_le_left, hle.trans inf_le_right⟩

private theorem proj_mem_range (hR : AffineBasisRangeCondition F p) {i j : J X} (f : i ⟶ j)
    {x : F.obj j} (hx : p.app j x ∈ U i) : ∃ y : F.obj i, F.map f y = x := by
  change x ∈ (p.app j) ⁻¹ᵁ U i at hx
  rw [← hR f] at hx
  exact hx

set_option maxHeartbeats 900000 in
-- Refine the overlap at its actual base point before using the original open immersion.
/-- The literal open restrictions make the diagram of schemes locally directed, using the
affine refinements of the actual intersections of affine opens. -/
theorem actualAffineBasisSchemeDiagram_isLocallyDirected (hR : AffineBasisRangeCondition F p) :
    (F ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k fi fj xi xj hEq
  change F.map fi xi = F.map fj xj at hEq
  have hi : p.app k (F.map fi xi) ∈ U i := by
    change F.map fi xi ∈ (p.app k) ⁻¹ᵁ U i
    rw [← hR fi]
    exact ⟨xi, rfl⟩
  have hj : p.app k (F.map fi xi) ∈ U j := by
    rw [hEq]
    change F.map fj xj ∈ (p.app k) ⁻¹ᵁ U j
    rw [← hR fj]
    exact ⟨xj, rfl⟩
  have hp : p.app k (F.map fi xi) = p.app i xi := by
    change (F.map fi ≫ p.app k) xi = p.app i xi
    rw [p.naturality fi]
    rfl
  obtain ⟨l, hl, hli, hlj⟩ := exists_affine_refining i j hi hj
  let a : l ⟶ i := homOfLE hli
  let b : l ⟶ j := homOfLE hlj
  obtain ⟨y, hy⟩ := proj_mem_range F p hR a (hp ▸ hl)
  refine ⟨l, a, b, y, hy, ?_⟩
  change F.map b y = xj
  apply (F.map fj).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, ← F.map_comp]
  rw [Subsingleton.elim (b ≫ fj) (a ≫ fi), F.map_comp, Scheme.Hom.comp_apply, hy]
  exact hEq

variable [hDir : (F ⋙ Scheme.forget).IsLocallyDirected]

/-- The glued scheme is the literal scheme colimit of its affine-open restrictions. -/
abbrev actualAffineBasisGluedScheme : Scheme.{0} := colimit F

/-- The structure morphism of the glued scheme comes from the original chart morphisms. -/
def actualAffineBasisGluedProjection : actualAffineBasisGluedScheme F ⟶ X :=
  colimit.desc F { pt := X, ι := p }

@[simp, reassoc]
theorem actualAffineBasisGluedProjection_chart (i : J X) :
    colimit.ι F i ≫ actualAffineBasisGluedProjection F p = p.app i :=
  colimit.ι_desc { pt := X, ι := p } i

set_option maxHeartbeats 900000 in
-- Locate a common affine refinement for representatives of the two chart images.
/-- Each original chart is exactly the inverse image of its original affine base open. -/
theorem actualAffineBasisGluedProjection_opensRange (hR : AffineBasisRangeCondition F p) (i : J X) :
    (actualAffineBasisGluedProjection F p) ⁻¹ᵁ U i = (colimit.ι F i).opensRange := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    have hy : p.app j y ∈ U i := by
      change (colimit.ι F j ≫ actualAffineBasisGluedProjection F p) y ∈ U i at hx
      rwa [actualAffineBasisGluedProjection_chart] at hx
    have hyj : p.app j y ∈ U j := by
      have h := hR (𝟙 j)
      rw [Scheme.Hom.opensRange_of_isIso] at h
      change y ∈ (p.app j) ⁻¹ᵁ U j
      rw [← h]
      exact trivial
    obtain ⟨l, hl, hlj, hli⟩ := exists_affine_refining j i hyj hy
    let a : l ⟶ j := homOfLE hlj
    let b : l ⟶ i := homOfLE hli
    obtain ⟨z, hz⟩ := proj_mem_range F p hR a hl
    refine ⟨F.map b z, ?_⟩
    change (F.map b ≫ colimit.ι F i) z = colimit.ι F j y
    rw [colimit.w, ← colimit.w F a, Scheme.Hom.comp_apply, hz]
  · rintro ⟨y, rfl⟩
    change (colimit.ι F i ≫ actualAffineBasisGluedProjection F p) y ∈ U i
    rw [actualAffineBasisGluedProjection_chart]
    have h := hR (𝟙 i)
    rw [Scheme.Hom.opensRange_of_isIso] at h
    change y ∈ (p.app i) ⁻¹ᵁ U i
    rw [← h]
    exact trivial

/-- Every affine chart is the actual Cartesian restriction of the glued projection. -/
theorem actualAffineBasisGluedProjection_chart_isPullback
    (hR : AffineBasisRangeCondition F p) (i : J X)
    (q : F.obj i ⟶ Spec Γ(X, i.val)) (hq : q ≫ i.property.fromSpec = p.app i) :
    IsPullback (colimit.ι F i) q (actualAffineBasisGluedProjection F p) i.property.fromSpec := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · rw [actualAffineBasisGluedProjection_chart, hq]
  · rw [i.property.opensRange_fromSpec]
    exact actualAffineBasisGluedProjection_opensRange F p hR i

end WP.AlgebraicGeometry.MarkedCurves
