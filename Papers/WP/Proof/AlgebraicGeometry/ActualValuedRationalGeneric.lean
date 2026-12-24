import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalModel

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

open RelativeP1 Generic
variable [Algebra ℂ R] {I : Type} {ρ : ℂ[X] →+* R} {x : I → R}
    {L : Type} [Field L] (φ : R →+* L)
local notation "σ" => φ.comp ρ
local notation "b" => Spec.map (CommRingCat.ofHom φ)

omit [Algebra ℂ R] in
theorem value_change (a : R) :
    value (φ a) ≫ ConicContraction.affineChange R L φ = b ≫ value a := by
  rw [value, ConicContraction.affineChange, value, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change eval (φ a) ((C r).map φ) = φ (eval a (C r))
    rw [Polynomial.map_C, eval_C, eval_C]
  change eval (φ a) (X.map φ) = φ (eval a X)
  rw [Polynomial.map_X, eval_X, eval_X]

omit [Algebra ℂ R] in
theorem points_change (i : Option I) :
    points L (σ) (φ ∘ x) i ≫ lineMap ρ φ = b ≫ points R ρ x i := by
  cases i with
  | none =>
    rw [points, points, Category.assoc, line_change, ← Category.assoc, ← map_zero φ,
      value_change, Category.assoc]
  | some j =>
    rw [points, points, Category.assoc, line_change, ← Category.assoc, Function.comp_apply,
      value_change, Category.assoc]

/-- The map to the original line induces an isomorphism of the generic fibre
with the original marked projective line over the given field extension. -/
theorem Model.generic (D : Model ρ x) (hi : Function.Injective φ) :
    ∃ u : Line ℂ L (σ) ⟶ D.src, u ≫ D.down = lineMap ρ φ ∧
      IsPullback u (toBase ℂ L (σ)) D.projection (b) ∧
      ∀ i, points L (σ) (φ ∘ x) i ≫ u = b ≫ D.marks i := by
  obtain ⟨u, hu, hp⟩ := D.steps.generic φ hi (line_square ρ φ)
  refine ⟨u, hu, hp, fun i => ?_⟩
  let z := b ≫ points R ρ x i
  have hz : z ≫ toBase ℂ R ρ = 𝟙 _ ≫ b := by
    rw [show z = _ from rfl, Category.assoc, (points_chart R ρ x i).some.section_eq,
      Category.comp_id, Category.id_comp]
  have : IsIso (pullback.snd D.down z) := D.steps.unchanged φ hi z _ hz
  have h₁ : (points L (σ) (φ ∘ x) i ≫ u) ≫ D.down = 𝟙 _ ≫ z := by
    rw [Category.assoc, hu, points_change, Category.id_comp]
  have h₂ : (b ≫ D.marks i) ≫ D.down = 𝟙 _ ≫ z := by
    rw [Category.assoc, D.image, Category.id_comp]
  have he : pullback.lift _ _ h₁ = pullback.lift _ _ h₂ := by
    rw [← cancel_mono (pullback.snd D.down z), pullback.lift_snd, pullback.lift_snd]
  exact (pullback.lift_fst _ _ h₁).symm.trans ((congrArg (· ≫ pullback.fst D.down z) he).trans
    (pullback.lift_fst _ _ h₂))

end WP.AlgebraicGeometry.MarkedCurves.SepTree
