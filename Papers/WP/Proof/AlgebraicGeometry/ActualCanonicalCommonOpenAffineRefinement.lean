import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalCommonOpenRefinement
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! A real affine chart can be refined by a common affine open around
any point on one of the actual open frames. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} (f : Y ⟶ X) (i : S ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
  {A : CommRingCat.{0}} (k : Spec A ⟶ S) [IsOpenImmersion k]

/-- The actual intersection with a common affine frame retains the
chosen point and is an affine open of a separated common source. -/
theorem actualCommonOpen_affineRefinement_open [S.IsSeparated]
    {V : S.Opens} (hV : IsAffineOpen V) (z : Spec A) (hz : k z ∈ V) :
    IsAffineOpen (V ⊓ k.opensRange) ∧ k z ∈ V ⊓ k.opensRange := by
  exact ⟨hV.inf (isAffineOpen_opensRange k), ⟨hz, ⟨z, rfl⟩⟩⟩

/-- The original scheme of sections of an affine subopen refines the
supplied affine chart by the literal open immersion into that chart. -/
def actualCommonOpen_affineRefinement_map {W : S.Opens} (hW : IsAffineOpen W)
    (h : W ≤ k.opensRange) : Spec Γ(S, W) ⟶ Spec A :=
  IsOpenImmersion.lift k hW.fromSpec (by
    rw [hW.range_fromSpec, ← Scheme.Hom.coe_opensRange]
    exact h)

@[reassoc (attr := simp)]
theorem actualCommonOpen_affineRefinement_map_comp {W : S.Opens} (hW : IsAffineOpen W)
    (h : W ≤ k.opensRange) : actualCommonOpen_affineRefinement_map k hW h ≫ k = hW.fromSpec :=
  IsOpenImmersion.lift_fac k hW.fromSpec _

instance actualCommonOpen_affineRefinement_map_isOpenImmersion {W : S.Opens}
    (hW : IsAffineOpen W) (h : W ≤ k.opensRange) :
    IsOpenImmersion (actualCommonOpen_affineRefinement_map k hW h) := by
  let l := actualCommonOpen_affineRefinement_map k hW h
  have : IsOpenImmersion (l ≫ k) :=
    (actualCommonOpen_affineRefinement_map_comp k hW h).symm ▸
      inferInstanceAs (IsOpenImmersion hW.fromSpec)
  exact IsOpenImmersion.of_comp l k

/-- A genuine common refinement containing a point is dominant over
its original affine chart when that chart is irreducible. -/
theorem actualCommonOpen_affineRefinement_map_isDominant [IrreducibleSpace (Spec A)]
    {W : S.Opens} (hW : IsAffineOpen W) (h : W ≤ k.opensRange) (w : S) (hw : w ∈ W) :
    IsDominant (actualCommonOpen_affineRefinement_map k hW h) := by
  let l := actualCommonOpen_affineRefinement_map k hW h
  have h₁ : (Set.range hW.fromSpec).Nonempty := ⟨w, hW.range_fromSpec.symm ▸ hw⟩
  obtain ⟨_, z, _⟩ := h₁
  refine ⟨?_⟩
  change Dense (Set.range l)
  rw [← Scheme.Hom.coe_opensRange]
  exact l.opensRange.isOpen.dense ⟨l z, ⟨z, rfl⟩⟩

/-- On the common refinement, both affine target images lie in their
specified original frame opens, with their literal inverse images. -/
theorem actualCommonOpen_affineRefinement_images
    (h : f ⁻¹ᵁ (i ≫ f).opensRange ≤ i.opensRange) {W : S.Opens} (hW : IsAffineOpen W)
    {U₀ : X.Opens} {V₀ : Y.Opens} (hU₀ : W ≤ (i ≫ f) ⁻¹ᵁ U₀) (hV₀ : W ≤ i ⁻¹ᵁ V₀) :
    let U := (i ≫ f) ''ᵁ W
    IsAffineOpen U ∧ IsAffineOpen (f ⁻¹ᵁ U) ∧ IsAffineOpen ((i ≫ f) ⁻¹ᵁ U) ∧
      U ≤ U₀ ∧ f ⁻¹ᵁ U ≤ V₀ ∧ (hW.fromSpec ≫ i ≫ f) ⁻¹ᵁ U = ⊤ := by
  let U := (i ≫ f) ''ᵁ W
  obtain ⟨hU, hV, hS⟩ := actualCommonOpen_affine_image_preimage f i h hW
  refine ⟨hU, hV, hS, ?_, ?_, ?_⟩
  · exact ((i ≫ f).image_mono hU₀).trans ((i ≫ f).image_preimage_le U₀)
  · rw [actualCommonOpen_image_preimage f i h W]
    exact (i.image_mono hV₀).trans (i.image_preimage_le V₀)
  · change hW.fromSpec ⁻¹ᵁ ((i ≫ f) ⁻¹ᵁ ((i ≫ f) ''ᵁ W)) = ⊤
    rw [(i ≫ f).preimage_image_eq]
    exact hW.fromSpec_preimage_self

end AlgebraicGeometry
