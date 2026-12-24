import Papers.WP.Proof.AlgebraicGeometry.ActualCombinedReciprocalPoles
import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart
import Papers.WP.Proof.Geometry.RelativeProjectiveLineMarkedComplements
import Papers.WP.Proof.Geometry.RelativeProjectiveLineReciprocalMorphisms

/-! Reciprocal poles on an original scheme define its relative projective line map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}}

private theorem reciprocalSections_pullback (A V : X.Opens) (g : Γ(X, A)) (f : Γ(X, V))
    (h : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1) :
    (pullback.fst A.ι V.ι).appTop (A.topIso.inv g) *
      (pullback.snd A.ι V.ι).appTop (V.topIso.inv f) = 1 := by
  let H := isPullback_opens_inf A V
  let i := H.isoPullback.hom
  apply (ConcreteCategory.bijective_of_isIso i.appTop).injective
  rw [map_mul, map_one]
  have h₁ := congrArg (fun v : Γ(X, A) ⟶ Γ((A ⊓ V).toScheme, ⊤) => v g)
    (actualPoleRestrict_appTop (show A ⊓ V ≤ A from inf_le_left))
  have h₂ := congrArg (fun v : Γ(X, V) ⟶ Γ((A ⊓ V).toScheme, ⊤) => v f)
    (actualPoleRestrict_appTop (show A ⊓ V ≤ V from inf_le_right))
  change (X.homOfLE (show A ⊓ V ≤ A from inf_le_left)).appTop (A.topIso.inv g) =
    (A ⊓ V).topIso.inv (actualPoleRestrict inf_le_left g) at h₁
  change (X.homOfLE (show A ⊓ V ≤ V from inf_le_right)).appTop (V.topIso.inv f) =
    (A ⊓ V).topIso.inv (actualPoleRestrict inf_le_right f) at h₂
  have e₁ : i.appTop ((pullback.fst A.ι V.ι).appTop (A.topIso.inv g)) =
      (X.homOfLE (show A ⊓ V ≤ A from inf_le_left)).appTop (A.topIso.inv g) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun m : (A ⊓ V).toScheme ⟶ A.toScheme => m.appTop (A.topIso.inv g))
      H.isoPullback_hom_fst
  have e₂ : i.appTop ((pullback.snd A.ι V.ι).appTop (V.topIso.inv f)) =
      (X.homOfLE (show A ⊓ V ≤ V from inf_le_right)).appTop (V.topIso.inv f) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun m : (A ⊓ V).toScheme ⟶ V.toScheme => m.appTop (V.topIso.inv f))
      H.isoPullback_hom_snd
  rw [e₁, e₂, h₁, h₂, ← map_mul, h, map_one]

private theorem sectionMorphism_preimage_coordinate (q : X ⟶ Spec (CommRingCat.of R))
    (s : Γ(X, ⊤)) :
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

set_option maxHeartbeats 1700000 in
-- The original relative chart pullback identifies the finite chart with the prescribed complement.
/-- An original reciprocal pair over an arbitrary coefficient algebra determines the map
to the actual relative projective line and identifies its original finite chart. -/
theorem exists_actualRelativeReciprocalPolePencil
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (q : X ⟶ Spec (CommRingCat.of R)) (A V : X.Opens) (g : Γ(X, A)) (f : Γ(X, V))
    (hCover : A ⊔ V = ⊤) (hBasic : X.basicOpen g = A ⊓ V)
    (hRec : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1) :
    ∃ E : X ⟶ Line K R ρ, E ≫ toBase K R ρ = q ∧
      E ⁻¹ᵁ (polynomialChart K R ρ true).opensRange = V ∧
      V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ polynomialChart K R ρ true ∧
      A.ι ≫ E = sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ≫ polynomialChart K R ρ false := by
  let W : Bool → X.Opens := fun b => if b then V else A
  let c : ∀ b, Γ((W b).toScheme, ⊤)
    | false => A.topIso.inv g
    | true => V.topIso.inv f
  obtain ⟨e, ⟨he, hCharts⟩, _⟩ :=
    existsUnique_relativeMorphism_of_reciprocalSections K R ρ q W c
      (by simpa [W] using hCover) (reciprocalSections_pullback A V g f hRec)
  let T := (polynomialChart K R ρ true).opensRange
  have hV : V.ι ≫ e = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫
      polynomialChart K R ρ true := hCharts true
  have hA : A.ι ≫ e = sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ≫
      polynomialChart K R ρ false := hCharts false
  have hPre : A.ι ⁻¹ᵁ (e ⁻¹ᵁ T) = A.toScheme.basicOpen (A.topIso.inv g) := by
    rw [← Scheme.Hom.comp_preimage, hA, Scheme.Hom.comp_preimage]
    change sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ⁻¹ᵁ
      (polynomialChart K R ρ false ⁻¹ᵁ (polynomialChart K R ρ (!false)).opensRange) = _
    rw [chart_preimage_other, sectionMorphism_preimage_coordinate]
  refine ⟨e, he, ?_, hV, hA⟩
  apply le_antisymm
  · intro y hyIm
    by_contra hy
    have hyA : y ∈ A :=
      (show y ∈ A ⊔ V from hCover.symm ▸ Set.mem_univ _).resolve_right hy
    have hyBasic : (⟨y, hyA⟩ : A.toScheme) ∈ A.toScheme.basicOpen (A.topIso.inv g) := by
      rw [← hPre]
      exact hyIm
    have him : y ∈ A.ι ''ᵁ A.toScheme.basicOpen (A.topIso.inv g) :=
      ⟨⟨y, hyA⟩, hyBasic, rfl⟩
    rw [A.ι_image_basicOpen_topIso_inv, hBasic] at him
    exact hy him.2
  · intro x hx
    refine ⟨sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ⟨x, hx⟩, ?_⟩
    exact (congrArg (fun u : V.toScheme ⟶ Line K R ρ => u ⟨x, hx⟩) hV).symm

/-- Finitely many mutually disjoint actual poles give a single original relative projective
line map whose finite chart is exactly the intersection of the original complements. -/
theorem exists_actualRelativeCombinedPolePencil
    (K : Type) [Field K] (ρ : Polynomial K →+* R) (q : X ⟶ Spec (CommRingCat.of R))
    {ι : Type} [Finite ι] (A V : ι → X.Opens) (g : ∀ i, Γ(X, A i)) (f : ∀ i, Γ(X, V i))
    (hCover : ∀ i, A i ⊔ V i = ⊤)
    (hBasic : ∀ i, X.basicOpen (g i) = A i ⊓ V i)
    (hDisj : ∀ i j : ι, i ≠ j → ∀ x : X, x ∉ V i → x ∈ V j)
    (hRec : ∀ i, actualPoleRestrict (show A i ⊓ V i ≤ A i from inf_le_left) (g i) *
      actualPoleRestrict (show A i ⊓ V i ≤ V i from inf_le_right) (f i) = 1) :
    ∃ E : X ⟶ Line K R ρ, E ≫ toBase K R ρ = q ∧
      E ⁻¹ᵁ (polynomialChart K R ρ true).opensRange = iInf V := by
  obtain ⟨B, b, z, hB, hz, hRec'⟩ :=
    exists_actualCombinedReciprocalPoles A V g f hCover hBasic hDisj hRec
  obtain ⟨E, hE, hChart, -, -⟩ :=
    exists_actualRelativeReciprocalPolePencil K ρ q B (iInf V) b z hB hz hRec'
  exact ⟨E, hE, hChart⟩

end WP.AlgebraicGeometry.MarkedCurves
