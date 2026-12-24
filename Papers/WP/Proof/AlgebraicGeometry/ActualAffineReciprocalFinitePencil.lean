import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeReciprocalPolePencil
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSchemeThreePointRigidity

/-! An affine reciprocal cover of a proper scheme gives a finite relative pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}}

private theorem coordinateOpen (q : X ⟶ Spec (CommRingCat.of R)) (s : Γ(X, ⊤)) :
    sectionMorphism q s ⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial R) =
      X.basicOpen s := by
  erw [← @basicOpen_eq_of_affine (CommRingCat.of (Polynomial R)) Polynomial.X,
    Scheme.preimage_basicOpen_top]
  have h := congrArg (fun g : CommRingCat.of (Polynomial R) ⟶ Γ(X, ⊤) => g Polynomial.X)
    (sectionMorphism_coordinates q s)
  change (sectionMorphism q s).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv Polynomial.X) =
      Polynomial.eval₂ (constants q).hom s Polynomial.X at h
  rw [Polynomial.eval₂_X] at h
  rw [h]

variable (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (q : X ⟶ Spec (CommRingCat.of R)) (A V : X.Opens)

private theorem secondChart (f : Γ(X, V)) (hCover : A ⊔ V = ⊤)
    (hf : X.basicOpen f = V ⊓ A)
    (E : X ⟶ Line K R ρ)
    (hV : V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ polynomialChart K R ρ true)
    (hA : ∀ x ∈ A, E x ∈ (polynomialChart K R ρ false).opensRange) :
    E ⁻¹ᵁ (polynomialChart K R ρ false).opensRange = A := by
  have h : V.ι ⁻¹ᵁ (E ⁻¹ᵁ (polynomialChart K R ρ false).opensRange) =
      V.toScheme.basicOpen (V.topIso.inv f) := by
    rw [← Scheme.Hom.comp_preimage, hV, Scheme.Hom.comp_preimage]
    change sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ⁻¹ᵁ
      (polynomialChart K R ρ true ⁻¹ᵁ (polynomialChart K R ρ (!true)).opensRange) = _
    rw [chart_preimage_other, coordinateOpen]
  refine le_antisymm ?_ (by
    intro x hx
    exact hA x hx)
  intro x hx
  by_contra hn
  have hxV : x ∈ V :=
    (show x ∈ A ⊔ V from hCover.symm ▸ Set.mem_univ _).resolve_left hn
  have hi : (⟨x, hxV⟩ : V.toScheme) ∈ V.toScheme.basicOpen (V.topIso.inv f) := by
    rw [← h]
    exact hx
  have him : x ∈ V.ι ''ᵁ V.toScheme.basicOpen (V.topIso.inv f) := ⟨⟨x, hxV⟩, hi, rfl⟩
  rw [V.ι_image_basicOpen_topIso_inv, hf] at him
  exact hn him.2

/-- This is a finite morphism over the original ground ring. Its preimages of both
standard opens are the prescribed affine opens on the given proper scheme. -/
theorem exists_actualAffineReciprocalFinitePencil [IsProper q]
    (g : Γ(X, A)) (f : Γ(X, V)) (hA : IsAffineOpen A) (hV : IsAffineOpen V)
    (hCover : A ⊔ V = ⊤) (hg : X.basicOpen g = A ⊓ V) (hf : X.basicOpen f = V ⊓ A)
    (hRec : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1) :
    ∃ E : X ⟶ Line K R ρ, IsFinite E ∧ E ≫ toBase K R ρ = q ∧
      E ⁻¹ᵁ (polynomialChart K R ρ false).opensRange = A ∧
      E ⁻¹ᵁ (polynomialChart K R ρ true).opensRange = V := by
  obtain ⟨E, hq, hv, ev, ea⟩ :=
    exists_actualRelativeReciprocalPolePencil K ρ q A V g f hCover hg hRec
  have ha : E ⁻¹ᵁ (polynomialChart K R ρ false).opensRange = A := by
    apply secondChart K ρ q A V f hCover hf E ev
    intro x hx
    refine ⟨sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ⟨x, hx⟩, ?_⟩
    exact (congrArg (fun u : A.toScheme ⟶ Line K R ρ => u ⟨x, hx⟩) ea).symm
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsSeparated (toBase K R ρ) := by
    change IsSeparated (Limits.pullback.snd (lineStructureMorphism K) (basePoint K R ρ))
    infer_instance
  let : IsProper (E ≫ toBase K R ρ) := hq.symm ▸ ‹IsProper q›
  refine ⟨E, IsFinite.iff_isProper_and_isAffineHom.mpr ⟨IsProper.of_comp E (toBase K R ρ), ?_⟩,
    hq, ha, hv⟩
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  obtain ⟨b, x, hx⟩ := (twoChartCover K R ρ).exists_eq y
  change polynomialChart K R ρ b x = y at hx
  refine ⟨(polynomialChart K R ρ b).opensRange, ⟨x, hx⟩,
    isAffineOpen_opensRange (polynomialChart K R ρ b), ?_⟩
  cases b
  · rwa [ha]
  · rwa [hv]

end WP.AlgebraicGeometry.MarkedCurves
