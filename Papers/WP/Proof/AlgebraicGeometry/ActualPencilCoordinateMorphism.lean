import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineReciprocalFinitePencil

/-! A finite projective-line map with prescribed coordinates on both charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {R : Type} [CommRing R] {X Z : Scheme.{0}}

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

/-- A map to the relative line realizing the indicated affine cover and coordinates. -/
structure Realizes (P : Coordinates X) (E : X ⟶ Line K R ρ) : Prop where
  ground : E ≫ toBase K R ρ = q
  openU : E ⁻¹ᵁ (polynomialChart K R ρ false).opensRange = P.U
  openV : E ⁻¹ᵁ (polynomialChart K R ρ true).opensRange = P.V
  chartU : P.U.ι ≫ E = sectionMorphism (P.U.ι ≫ q) (P.U.topIso.inv P.g) ≫
    polynomialChart K R ρ false
  chartV : P.V.ι ≫ E = sectionMorphism (P.V.ι ≫ q) (P.V.topIso.inv P.f) ≫
    polynomialChart K R ρ true

/-- Keep the two coordinate identities in the finite pencil construction. -/
theorem exists_finite [IsProper q] (P : Coordinates X) :
    ∃ E : X ⟶ Line K R ρ, IsFinite E ∧ Realizes K ρ q P E := by
  obtain ⟨A, V, g, f, hA, hV, hCover, hg, hf, hRec⟩ := P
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
    hq, ha, hv, ea, ev⟩
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro y
  obtain ⟨b, x, hx⟩ := (twoChartCover K R ρ).exists_eq y
  change polynomialChart K R ρ b x = y at hx
  refine ⟨(polynomialChart K R ρ b).opensRange, ⟨x, hx⟩,
    isAffineOpen_opensRange (polynomialChart K R ρ b), ?_⟩
  cases b
  · rwa [ha]
  · rwa [hv]

variable {K ρ q}

private theorem restrict_chart {U : X.Opens} {W : Z.Opens} {g : Γ(X, U)} {f : Γ(Z, W)}
    {E : X ⟶ Line K R ρ} {b : Bool} (i : Z ⟶ X) (h : W ≤ i ⁻¹ᵁ U)
    (hf : i.appLE U W h g = f)
    (hE : U.ι ≫ E = sectionMorphism (U.ι ≫ q) (U.topIso.inv g) ≫ polynomialChart K R ρ b) :
    W.ι ≫ i ≫ E = sectionMorphism (W.ι ≫ i ≫ q) (W.topIso.inv f) ≫
      polynomialChart K R ρ b := by
  let m := i.resLE U W h
  have hmap : U.topIso.inv ≫ m.appTop = i.appLE U W h ≫ W.topIso.inv := by
    unfold m
    rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]
  have he : m.appTop (U.topIso.inv g) = W.topIso.inv f :=
    (ConcreteCategory.congr_hom hmap g).trans (congrArg W.topIso.inv hf)
  have hw : m ≫ U.ι = W.ι ≫ i := Scheme.Hom.resLE_comp_ι i h
  rw [← Category.assoc, ← hw, Category.assoc, hE, ← Category.assoc m, sectionMorphism_comp,
    he, ← Category.assoc m, hw, Category.assoc]

theorem Realizes.restrict {P : Coordinates Z} {Q : Coordinates X} {E : X ⟶ Line K R ρ}
    {i : Z ⟶ X} (h : Realizes K ρ q Q E) (hi : Lifts i P Q) :
    Realizes K ρ (i ≫ q) P (i ≫ E) where
  ground := by rw [Category.assoc, h.ground]
  openU := by rw [Scheme.Hom.comp_preimage, h.openU, hi.opensU]
  openV := by rw [Scheme.Hom.comp_preimage, h.openV, hi.opensV]
  chartU := restrict_chart i hi.opensU.ge hi.coordU h.chartU
  chartV := restrict_chart i hi.opensV.ge hi.coordV h.chartV

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
