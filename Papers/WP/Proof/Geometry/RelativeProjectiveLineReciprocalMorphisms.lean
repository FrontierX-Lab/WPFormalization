import Papers.WP.Proof.Geometry.RelativeProjectiveLineCharts
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! A pair of reciprocal functions on an actual two-open cover gives
the whole morphism to the original relative projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.Geometry.RelativeP1

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)
  {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))

private def laurentSectionMorphism {Z : Scheme.{0}} (r : Z ⟶ Spec (CommRingCat.of R))
    (x : Γ(Z, ⊤)ˣ) : Z ⟶ Spec (CommRingCat.of (LaurentPolynomial R)) :=
  ΓSpec.adjunction.homEquiv Z (op (CommRingCat.of (LaurentPolynomial R)))
    (CommRingCat.ofHom (LaurentPolynomial.eval₂ (constants r).hom x)).op

private theorem laurentSection_coordinates {Z : Scheme.{0}}
    (r : Z ⟶ Spec (CommRingCat.of R)) (x : Γ(Z, ⊤)ˣ) :
    (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))).inv ≫
        (laurentSectionMorphism R r x).appTop =
      CommRingCat.ofHom (LaurentPolynomial.eval₂ (constants r).hom x) :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _

private theorem laurentSection_comp_overlap {Z : Scheme.{0}}
    (r : Z ⟶ Spec (CommRingCat.of R)) (x : Γ(Z, ⊤)ˣ) (b : Bool) :
    laurentSectionMorphism R r x ≫ overlapMorphism R b =
      sectionMorphism r (if b then x.val else x.inv) := by
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op, Scheme.Hom.comp_appTop,
    overlapMorphism, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
    laurentSection_coordinates, sectionMorphism_coordinates]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change LaurentPolynomial.eval₂ (constants r).hom x (overlapRingMap R b (C a)) =
      Polynomial.eval₂ (constants r).hom _ (C a)
    rw [overlapRingMap_C, LaurentPolynomial.eval₂_C, Polynomial.eval₂_C]
  · change LaurentPolynomial.eval₂ (constants r).hom x (overlapRingMap R b X) =
      Polynomial.eval₂ (constants r).hom _ X
    rw [overlapRingMap_X, Polynomial.eval₂_X]
    cases b <;> simp [LaurentPolynomial.eval₂_T]

variable (U : Bool → X.Opens) (s : ∀ b, Γ((U b).toScheme, ⊤))

private def reciprocalCover (hU : U false ⊔ U true = ⊤) : X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => (U b).toScheme) (fun b => (U b).ι)
    (fun x => by
      have hx : x ∈ U false ⊔ U true := by rw [hU]; trivial
      rcases (show x ∈ U false ∨ x ∈ U true from hx) with h | h
      · exact ⟨false,⟨x,h⟩,rfl⟩
      · exact ⟨true,⟨x,h⟩,rfl⟩) (fun _ => inferInstance)

private def coordinateMap (b : Bool) : (U b).toScheme ⟶ Line K R ρ :=
  sectionMorphism ((U b).ι ≫ q) (s b) ≫ polynomialChart K R ρ b

private theorem reciprocal_coordinateMaps_compatible
    (hs : (pullback.fst (U false).ι (U true).ι).appTop (s false) *
      (pullback.snd (U false).ι (U true).ι).appTop (s true) = 1) :
    ∀ b₀ b₁ : Bool, pullback.fst (U b₀).ι (U b₁).ι ≫ coordinateMap K R ρ q U s b₀ =
      pullback.snd _ _ ≫ coordinateMap K R ρ q U s b₁ := by
  let w₀ := pullback.fst (U false).ι (U true).ι
  let w₁ := pullback.snd (U false).ι (U true).ι
  let r := w₀ ≫ (U false).ι ≫ q
  have hr : r = w₁ ≫ (U true).ι ≫ q := by simp only [r,w₀,w₁,pullback.condition_assoc]
  let x : Γ(pullback (U false).ι (U true).ι, ⊤)ˣ :=
    ⟨w₁.appTop (s true), w₀.appTop (s false), (mul_comm _ _).trans hs, hs⟩
  have h := congrArg (fun m => laurentSectionMorphism R r x ≫ m) (overlap_square K R ρ)
  simp only [← Category.assoc, laurentSection_comp_overlap] at h
  change sectionMorphism r (w₀.appTop (s false)) ≫ polynomialChart K R ρ false =
    sectionMorphism r (w₁.appTop (s true)) ≫ polynomialChart K R ρ true at h
  have hc : w₀ ≫ coordinateMap K R ρ q U s false = w₁ ≫ coordinateMap K R ρ q U s true := by
    simp only [coordinateMap, ← Category.assoc, sectionMorphism_comp]
    rw [Category.assoc w₀, Category.assoc w₁, ← hr]
    exact h
  intro b₀ b₁
  cases b₀ <;> cases b₁
  · rw [show pullback.fst (U false).ι (U false).ι = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  · exact hc
  · exact NonzeroProjectiveLine.bool_overlap_compatible _ _ _ _ _ _
      (IsPullback.of_hasPullback (U false).ι (U true).ι).flip hc.symm
  · rw [show pullback.fst (U true).ι (U true).ι = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]

/-- The two actual reciprocal coordinate functions uniquely define a
morphism to the relative line, with the original affine readouts. -/
theorem existsUnique_relativeMorphism_of_reciprocalSections
    (hU : U false ⊔ U true = ⊤)
    (hs : (pullback.fst (U false).ι (U true).ι).appTop (s false) *
      (pullback.snd (U false).ι (U true).ι).appTop (s true) = 1) :
    ∃! e : X ⟶ Line K R ρ, (e ≫ toBase K R ρ = q) ∧
      ∀ b : Bool, (U b).ι ≫ e =
        sectionMorphism ((U b).ι ≫ q) (s b) ≫ polynomialChart K R ρ b := by
  let C := reciprocalCover U hU
  let e := C.glueMorphisms (coordinateMap K R ρ q U s)
    (reciprocal_coordinateMaps_compatible K R ρ q U s hs)
  have he (b : Bool) : (U b).ι ≫ e = coordinateMap K R ρ q U s b :=
    C.ι_glueMorphisms _ _ b
  refine ⟨e,⟨?_,he⟩,?_⟩
  · apply C.hom_ext
    intro b
    change (U b).ι ≫ e ≫ toBase K R ρ = (U b).ι ≫ q
    rw [← Category.assoc, he, coordinateMap, Category.assoc, polynomialChart_ground]
    exact sectionMorphism_ground _ _
  · intro e' h
    exact C.hom_ext e' e fun b => (h.2 b).trans (he b).symm

end WP.Geometry.RelativeP1
