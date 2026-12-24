import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionSmoothRelativeDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit

/-! The open locus of a fixed smooth relative dimension and its actual
finite-stage descent along affine transitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {T S X : Scheme.{0}} (s : T ⟶ S) (p : X ⟶ S) (d : ℕ)

private abbrev SmoothDimensionOpen := {V : X.Opens // SmoothOfRelativeDimension d (V.ι ≫ p)}

/-- The union of the actual smooth neighbourhoods having the given dimension. -/
def actualSmoothRelativeDimensionOpen : X.Opens :=
  ⨆ U : SmoothDimensionOpen p d, U.1

private theorem actualSmoothRelativeDimension_of_preimageOpen
    (U : X.Opens) (n : ℕ) (hU : SmoothOfRelativeDimension n (U.ι ≫ p)) :
    SmoothOfRelativeDimension n
      (((pullback.snd s p) ⁻¹ᵁ U).ι ≫ pullback.fst s p) := by
  let R := isPullback_morphismRestrict (pullback.snd s p) U
  exact MorphismProperty.of_isPullback
    (R.paste_vert (IsPullback.of_hasPullback s p).flip) hU

/-- When the actual scalar extension has the fixed relative dimension,
its projection lands in the union of those open neighbourhoods. -/
theorem actualSmoothRelativeDimensionOpen_preimage_eq_top [Smooth p]
    (h : SmoothOfRelativeDimension d (pullback.fst s p)) :
    (pullback.snd s p) ⁻¹ᵁ actualSmoothRelativeDimensionOpen p d = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨U, n, hx, hU⟩ := actualSmooth_exists_fixedRelativeDimensionNeighbourhood p
    (pullback.snd s p x)
  let V := (pullback.snd s p) ⁻¹ᵁ U
  let x' : V.toScheme := ⟨x, hx⟩
  have hn := actualSmoothRelativeDimension_of_preimageOpen s p U n hU
  have _ : SmoothOfRelativeDimension d (pullback.fst s p) := h
  have hD : SmoothOfRelativeDimension d (V.ι ≫ pullback.fst s p) :=
    zero_add d ▸ (inferInstanceAs (SmoothOfRelativeDimension (0 + d) (V.ι ≫ pullback.fst s p)))
  have hEq := WP.Geometry.Prestable.smoothRelativeDimension_eq_of_nonempty
    (V.ι ≫ pullback.fst s p) x' n d hn hD
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨(⟨U, hEq ▸ hU⟩ : SmoothDimensionOpen p d), hx⟩

/-- Pulling back only into the good locus gives the same exact smooth
relative dimension on the pulled-back morphism. -/
theorem actualSmoothRelativeDimension_of_preimageOpen_eq_top
    (h : (pullback.snd s p) ⁻¹ᵁ actualSmoothRelativeDimensionOpen p d = ⊤) :
    SmoothOfRelativeDimension d (pullback.fst s p) := by
  let V (U : SmoothDimensionOpen p d) := (pullback.snd s p) ⁻¹ᵁ U.1
  have hCover : ⨆ U, V U = ⊤ := by
    simpa only [V, Scheme.Hom.preimage_iSup, actualSmoothRelativeDimensionOpen] using h
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top V
    (P := @SmoothOfRelativeDimension d) hCover).mpr
  intro U
  exact actualSmoothRelativeDimension_of_preimageOpen s p U.1 d U.2

variable {I : Type} [Category.{0} I] [IsCofiltered I]

/-- Fixed relative dimension on the original scalar extension descends
quantitatively to the same dimension on an actual finite stage. -/
theorem exists_actualFiniteStageSmoothRelativeDimension
    (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
    (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q) (hc : IsLimit c)
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i, CompactSpace ↥(pullback (t.app i) p)] [Smooth p]
    (h : SmoothOfRelativeDimension d (pullback.fst q p)) :
    ∃ i : I, SmoothOfRelativeDimension d (pullback.fst (t.app i) p) := by
  classical
  let F := actualBaseChangedAffineTransitionDiagram D t p
  let c' := actualBaseChangedAffineTransitionCone D t p c q hq
  let hc' := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  let i : I := Classical.choice (IsCofiltered.nonempty (C := I))
  let pᵢ := pullback.fst (t.app i) p
  let qᵢ := c.π.app i
  let B := (actualBaseChangedAffineTransitionCone_π_isPullback D t p c q hq i).flip
  let V := actualSmoothRelativeDimensionOpen pᵢ d
  have hNew : SmoothOfRelativeDimension d (pullback.fst qᵢ pᵢ) := by
    apply (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension d) B.isoPullback.hom _).mp
    rwa [B.isoPullback_hom_fst]
  have hV : c'.π.app i ⁻¹ᵁ V = ⊤ := by
    have H := actualSmoothRelativeDimensionOpen_preimage_eq_top qᵢ pᵢ d hNew
    rw [← show B.isoPullback.hom ≫ pullback.snd qᵢ pᵢ = c'.π.app i from
      B.isoPullback_hom_snd, Scheme.Hom.comp_preimage, H, Scheme.Hom.preimage_top]
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (F.map u) := inferInstanceAs
    (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  have _ (j : I) : CompactSpace ↥(F.obj j) := inferInstanceAs (CompactSpace ↥(pullback (t.app j) p))
  obtain ⟨j, v, hv⟩ := exists_map_eq_top F c' hc' V hV
  let J := (actualBaseChangedAffineTransitionDiagram_map_isPullback D t p v).flip
  have hJ : pullback.snd (D.map v) pᵢ ⁻¹ᵁ V = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := J.isoPullback.hom.homeomorph.surjective y
    have H : x ∈ (F.map v) ⁻¹ᵁ V := by rw [hv]; trivial
    change pullback.snd (D.map v) pᵢ (J.isoPullback.hom x) ∈ V
    rw [← Scheme.Hom.comp_apply, J.isoPullback_hom_snd]
    exact H
  have H := actualSmoothRelativeDimension_of_preimageOpen_eq_top (D.map v) pᵢ d hJ
  refine ⟨j, ?_⟩
  rw [← J.isoPullback_hom_fst]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@SmoothOfRelativeDimension d) J.isoPullback.hom _).mpr H

end WP.AlgebraicGeometry.MarkedCurves
