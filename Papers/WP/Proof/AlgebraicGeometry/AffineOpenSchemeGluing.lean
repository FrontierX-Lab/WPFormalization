import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Affine opens of a scheme with affine diagonal give effective gluing of a scheme
whose local charts already agree by genuine restriction of opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace.Opens

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsAffineHom (pullback.diagonal (terminal.from X))]

private abbrev J (X : Scheme.{0}) := X.affineOpens
private abbrev U (i : J X) : X.Opens := i.val

variable (F : J X ⥤ Scheme.{0}) (p : F ⟶ (Functor.const (J X)).obj X)
  [∀ {i j : J X} (f : i ⟶ j), IsOpenImmersion (F.map f)]

private abbrev AffineOpenRangeCondition := ∀ {i j : J X} (f : i ⟶ j),
  (F.map f).opensRange = (p.app j) ⁻¹ᵁ U i

private def affineOpenMeet (i j : J X) : J X :=
  ⟨U i ⊓ U j, IsAffineOpen.inf i.property j.property⟩

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
private theorem proj_mem_range (hR : AffineOpenRangeCondition F p) {i j : J X} (f : i ⟶ j)
    {x : F.obj j} (hx : p.app j x ∈ U i) : ∃ y : F.obj i, F.map f y = x := by
  change x ∈ (p.app j) ⁻¹ᵁ U i at hx
  rw [← hR f] at hx
  exact hx

/-- The literal open restrictions make the diagram of schemes locally directed, using the
actual intersections of affine opens. -/
theorem affineOpenSchemeDiagram_isLocallyDirected (hR : AffineOpenRangeCondition F p) :
    (F ⋙ Scheme.forget).IsLocallyDirected := by
  constructor
  intro i j k fi fj xi xj hEq
  change F.map fi xi = F.map fj xj at hEq
  let l := affineOpenMeet i j
  let a : l ⟶ i := homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)
  let b : l ⟶ j := homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)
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
  obtain ⟨y, hy⟩ := proj_mem_range F p hR a (show p.app i xi ∈ U l from hp ▸ ⟨hi, hj⟩)
  refine ⟨l, a, b, y, hy, ?_⟩
  change F.map b y = xj
  apply (F.map fj).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, ← F.map_comp]
  rw [Subsingleton.elim (b ≫ fj) (a ≫ fi), F.map_comp, Scheme.Hom.comp_apply, hy]
  exact hEq

variable [hDir : (F ⋙ Scheme.forget).IsLocallyDirected]

/-- The glued scheme is the literal scheme colimit of its affine-open restrictions. -/
abbrev affineOpenGluedScheme : Scheme.{0} := colimit F

/-- The structure morphism of the glued scheme comes from the original chart morphisms. -/
def affineOpenGluedProjection : affineOpenGluedScheme F ⟶ X :=
  colimit.desc F { pt := X, ι := p }

omit [IsAffineHom (pullback.diagonal (terminal.from X))] in
@[simp, reassoc]
theorem affineOpenGluedProjection_chart (i : J X) :
    colimit.ι F i ≫ affineOpenGluedProjection F p = p.app i :=
  colimit.ι_desc { pt := X, ι := p } i

/-- Each original chart is exactly the inverse image of its original affine base open. -/
theorem affineOpenGluedProjection_opensRange (hR : AffineOpenRangeCondition F p) (i : J X) :
    (affineOpenGluedProjection F p) ⁻¹ᵁ U i = (colimit.ι F i).opensRange := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
    have hy : p.app j y ∈ U i := by
      change (colimit.ι F j ≫ affineOpenGluedProjection F p) y ∈ U i at hx
      rwa [affineOpenGluedProjection_chart] at hx
    let l := affineOpenMeet j i
    let a : l ⟶ j := homOfLE (show U j ⊓ U i ≤ U j from inf_le_left)
    let b : l ⟶ i := homOfLE (show U j ⊓ U i ≤ U i from inf_le_right)
    have hyj : p.app j y ∈ U j := by
      have h := hR (𝟙 j)
      rw [Scheme.Hom.opensRange_of_isIso] at h
      change y ∈ (p.app j) ⁻¹ᵁ U j
      rw [← h]
      exact trivial
    obtain ⟨z, hz⟩ := proj_mem_range F p hR a (show p.app j y ∈ U l from ⟨hyj, hy⟩)
    refine ⟨F.map b z, ?_⟩
    change (F.map b ≫ colimit.ι F i) z = colimit.ι F j y
    rw [colimit.w, ← colimit.w F a, Scheme.Hom.comp_apply, hz]
  · rintro ⟨y, rfl⟩
    change (colimit.ι F i ≫ affineOpenGluedProjection F p) y ∈ U i
    rw [affineOpenGluedProjection_chart]
    have h := hR (𝟙 i)
    rw [Scheme.Hom.opensRange_of_isIso] at h
    change y ∈ (p.app i) ⁻¹ᵁ U i
    rw [← h]
    exact trivial

end WP.AlgebraicGeometry.MarkedCurves
