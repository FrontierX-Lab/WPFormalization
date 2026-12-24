import Papers.WP.Proof.AlgebraicGeometry.ActualPrincipalCartierPointChart
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualPoleGlobalFibre
import Papers.WP.Proof.Geometry.RelativeProjectiveLineMarkedComplements

/-! A pair of reciprocal regular coordinates defines a map to the original
projective line, with an exact inverse image for the finite chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.RelativeP1 WP.Geometry.GroundSections
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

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

private theorem sectionMorphism_preimage_coordinate (q : X ⟶ Spec (CommRingCat.of K))
    (s : Γ(X, ⊤)) :
    sectionMorphism q s ⁻¹ᵁ PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) =
      X.basicOpen s := by
  erw [← @basicOpen_eq_of_affine (CommRingCat.of (Polynomial K)) Polynomial.X,
    Scheme.preimage_basicOpen_top]
  have h := congrArg (fun g : CommRingCat.of (Polynomial K) ⟶ Γ(X, ⊤) => g Polynomial.X)
    (sectionMorphism_coordinates q s)
  change (sectionMorphism q s).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv Polynomial.X) =
      Polynomial.eval₂ (constants q).hom s Polynomial.X at h
  rw [Polynomial.eval₂_X] at h
  rw [h]

set_option maxHeartbeats 1700000 in
-- The projective transition equations and the actual open images elaborate together.
/-- The actual reciprocal sections give the exact finite-chart inverse image
and the two original chart morphisms on the projective line. -/
theorem exists_actualReciprocalProjectiveLineMap_withChart
    (q : X ⟶ Spec (CommRingCat.of K)) (A V : X.Opens) (g : Γ(X, A)) (f : Γ(X, V))
    (hCover : A ⊔ V = ⊤) (hBasic : X.basicOpen g = A ⊓ V)
    (hRec : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧
      E ⁻¹ᵁ (linePolynomialChart K true).opensRange = V ∧
      V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫ linePolynomialChart K true ∧
      A.ι ≫ E = sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ≫ linePolynomialChart K false := by
  let ρ := Polynomial.evalRingHom (0 : K)
  let W : Bool → X.Opens := fun b => if b then V else A
  let c : ∀ b, Γ((W b).toScheme, ⊤)
    | false => A.topIso.inv g
    | true => V.topIso.inv f
  obtain ⟨e, ⟨he, hCharts⟩, _⟩ :=
    existsUnique_relativeMorphism_of_reciprocalSections K K ρ q W c
      (by simpa [W] using hCover) (reciprocalSections_pullback A V g f hRec)
  let T := (polynomialChart K K ρ true).opensRange
  have hV : V.ι ≫ e = sectionMorphism (V.ι ≫ q) (V.topIso.inv f) ≫
      polynomialChart K K ρ true := hCharts true
  have hA : A.ι ≫ e = sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ≫
      polynomialChart K K ρ false := hCharts false
  have hPre : A.ι ⁻¹ᵁ (e ⁻¹ᵁ T) = A.toScheme.basicOpen (A.topIso.inv g) := by
    rw [← Scheme.Hom.comp_preimage, hA, Scheme.Hom.comp_preimage]
    change sectionMorphism (A.ι ≫ q) (A.topIso.inv g) ⁻¹ᵁ
      (polynomialChart K K ρ false ⁻¹ᵁ (polynomialChart K K ρ (!false)).opensRange) = _
    rw [chart_preimage_other, sectionMorphism_preimage_coordinate]
  have hBase : basePoint K K ρ = 𝟙 _ := by
    rw [basePoint, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    exact Polynomial.eval_C
  have hToLine : IsIso (toLine K K ρ) := by
    change IsIso (pullback.fst (lineStructureMorphism K) (basePoint K K ρ))
    rw [hBase]
    infer_instance
  let : IsIso (toLine K K ρ) := hToLine
  let E := e ≫ toLine K K ρ
  have hE : E ≫ lineStructureMorphism K = q := by
    change e ≫ pullback.fst (lineStructureMorphism K) (basePoint K K ρ) ≫
      lineStructureMorphism K = q
    rw [pullback.condition]
    have hB : toBase K K ρ ≫ basePoint K K ρ = toBase K K ρ := by
      simpa only [Category.comp_id] using congrArg (fun u => toBase K K ρ ≫ u) hBase
    rw [show pullback.snd (lineStructureMorphism K) (basePoint K K ρ) = toBase K K ρ from rfl,
      hB]
    exact he
  have hT : T = (toLine K K ρ) ⁻¹ᵁ (linePolynomialChart K true).opensRange :=
    polynomialChart_range K K ρ true
  have hCoeff : coefficientMap K K ρ = RingHom.id K :=
    RingHom.ext fun _ => Polynomial.eval_C
  have hChart (b : Bool) : polynomialChart K K ρ b ≫ toLine K K ρ = linePolynomialChart K b := by
    rw [polynomialChart_original, hCoeff, Polynomial.mapRingHom_id]
    change Spec.map (𝟙 (CommRingCat.of (Polynomial K))) ≫ linePolynomialChart K b = _
    rw [Spec.map_id, Category.id_comp]
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · change (e ≫ toLine K K ρ) ⁻¹ᵁ (linePolynomialChart K true).opensRange = V
    rw [Scheme.Hom.comp_preimage, ← hT]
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
      exact (congrArg (fun u : V.toScheme ⟶ Line K K ρ => u ⟨x, hx⟩) hV).symm
  · rw [← Category.assoc, hV, Category.assoc, hChart]
  · rw [← Category.assoc, hA, Category.assoc, hChart]

/-- The two actual coordinates separate points in the finite chart from those
in the original pole locus. -/
theorem exists_actualReciprocalProjectiveLineMap
    (q : X ⟶ Spec (CommRingCat.of K)) (A V : X.Opens) (g : Γ(X, A)) (f : Γ(X, V))
    (hCover : A ⊔ V = ⊤) (hBasic : X.basicOpen g = A ⊓ V)
    (hRec : actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
      actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧
      ∀ x y : X, x ∈ V → y ∉ V → E x ≠ E y := by
  obtain ⟨E, hE, hV, -, -⟩ :=
    exists_actualReciprocalProjectiveLineMap_withChart q A V g f hCover hBasic hRec
  refine ⟨E, hE, fun x y hx hy hxy => ?_⟩
  apply hy
  rw [← hV] at hx ⊢
  change E y ∈ (linePolynomialChart K true).opensRange
  exact hxy ▸ (show E x ∈ (linePolynomialChart K true).opensRange from hx)

end WP.AlgebraicGeometry.MarkedCurves
