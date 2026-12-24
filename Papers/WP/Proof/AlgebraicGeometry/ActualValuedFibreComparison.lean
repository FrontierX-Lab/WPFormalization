import Papers.WP.Proof.AlgebraicGeometry.ActualValuedAcyclicComparison

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.RelativeP1 ConicContraction
open Opposite

namespace Clean
open Generic
variable {K : Type} [Field K] (ρ : ℂ[X] →+* R) (φ : R →+* K)
local notation "P" => RelativeP1.Line ℂ R ρ
local notation "σ" => φ.comp ρ
local notation "L" => RelativeP1.Line ℂ K (σ)
local notation "F" => BaseChange.Fibre ℂ K (σ)
local notation "H" => RelativeP1.polynomialChart ℂ K (σ)
local notation "m" => morphism ℂ R ρ false
local notation "c" => morphism ℂ K (σ) false
local notation "α" => conicChange ℂ R ρ K φ (σ) rfl

theorem base_change : IsPullback (α) (c) (m) (lineMap ρ φ) := by
  apply IsPullback.of_bot _ _ (line_square ρ φ)
  · rw [over_base,over_base]
    exact conicChange_square _ _ _ _ _ _ _
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ toLine ℂ R ρ = (_ ≫ _) ≫ toLine ℂ R ρ
    rw [Category.assoc, contraction_change, Category.assoc,
      show lineMap ρ φ ≫ toLine ℂ R ρ = toLine ℂ K (σ) from pullback.lift_fst _ _ _]
  change (_ ≫ _) ≫ toBase ℂ R ρ = (_ ≫ _) ≫ toBase ℂ R ρ
  rw [Category.assoc, over_base, Category.assoc, (line_square ρ φ).w, ← Category.assoc,
    over_base]
  exact (conicChange_square _ _ _ _ _ _ _).w

theorem chart {a : U ⟶ P} [IsOpenImmersion a] {j : T ⟶ U} {w : T ⟶ L}
    (h : IsPullback j w a (lineMap ρ φ))
    (ha : Set.range a ⊆ Set.range (RelativeP1.polynomialChart ℂ R ρ false)) :
    ActualContractionAcyclicChart (c) w := by
  have : IsOpenImmersion w := MorphismProperty.of_isPullback h inferInstance
  have hw : Set.range w ⊆ Set.range (H false) := by
    rintro _ ⟨z,rfl⟩
    change w z ∈ (H false).opensRange
    have he : w z ∈ lineMap ρ φ ⁻¹ᵁ (RelativeP1.polynomialChart ℂ R ρ false).opensRange :=
      ha ⟨j z, congrArg (fun f => f z) h.w⟩
    rw [polynomialChart_range, ← Scheme.Hom.comp_preimage, show lineMap ρ φ ≫ toLine ℂ R ρ =
      toLine ℂ K (σ) from pullback.lift_fst _ _ _, ← polynomialChart_range] at he
    exact he
  let r := IsOpenImmersion.lift (H false) w hw
  have hr : r ≫ H false = w := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion r := by
    have : IsOpenImmersion (r ≫ H false) := by rw [hr]; infer_instance
    exact IsOpenImmersion.of_comp r (H false)
  rw [← hr]
  intro X _ t _
  exact ActualContractionAcyclicChart.precomp (conic_chart (σ)) r t

theorem comparison {a : U ⟶ P} [IsOpenImmersion a] {j : T ⟶ U}
    {s : T ⟶ Spec (CommRingCat.of K)}
    (h : IsPullback j s (a ≫ toBase ℂ R ρ) (Spec.map (CommRingCat.ofHom φ)))
    (ha : Set.range a ⊆ Set.range (RelativeP1.polynomialChart ℂ R ρ false))
    {f : V ⟶ BaseChange.Fibre ℂ R ρ} {p : V ⟶ T} (hp : IsPullback f p (m) (j ≫ a))
    {k : Y ⟶ Z} {b : T ⟶ Z} {u : V ⟶ Y} (he : IsPullback u p k b) :
    ActualContractionAcyclicChart k b := by
  have hw := h.of_bot' (line_square ρ φ)
  rw [hw.w] at hp
  apply transport (hp.of_right' (base_change ρ φ)) he
  intro X _ t _
  exact chart ρ φ hw ha t

end Clean

end WP.AlgebraicGeometry.MarkedCurves.SepTree
