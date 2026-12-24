import Papers.WP.Proof.AlgebraicGeometry.ActualConicBaseChangeMap
import Papers.WP.Proof.Geometry.UnitConicRelativeP1
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedSeparationTree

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

namespace Generic
open ConicContraction UnitConicP1 RelativeP1
variable {L : Type} [CommRing L] (ρ : ℂ[X] →+* R) (φ : R →+* L)
local notation "σ" => φ.comp ρ
local notation "b" => Spec.map (CommRingCat.ofHom φ)
local notation "P" => BaseChange.structureMorphism ℂ R ρ
local notation "Q" => RelativeP1.toBase ℂ R ρ
local notation "p" => BaseChange.structureMorphism ℂ L (σ)
local notation "q" => RelativeP1.toBase ℂ L (σ)
local notation "α" => conicChange ℂ R ρ L φ (σ) rfl

theorem base_change : b ≫ basePoint ℂ R ρ = basePoint ℂ L (σ) := by
  rw [basePoint, basePoint, ← Spec.map_comp]
  rfl

def lineMap : Line ℂ L (σ) ⟶ Line ℂ R ρ :=
  pullback.lift (toLine ℂ L (σ)) (q ≫ b) (by
    rw [Category.assoc, base_change]
    exact pullback.condition)

theorem line_square : IsPullback (lineMap ρ φ) (q) (Q) (b) := by
  apply IsPullback.of_right _ (show lineMap ρ φ ≫ Q = q ≫ b from pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback (NonzeroProjectiveLine.lineStructureMorphism ℂ) (basePoint ℂ R ρ))
  rw [lineMap, pullback.lift_fst, base_change]
  exact IsPullback.of_hasPullback _ _

theorem line_change (i : Bool) :
    RelativeP1.polynomialChart ℂ L (σ) i ≫ lineMap ρ φ =
      affineChange R L φ ≫ RelativeP1.polynomialChart ℂ R ρ i := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ toLine ℂ R ρ = (_ ≫ _) ≫ toLine ℂ R ρ
    have hh : lineMap ρ φ ≫ toLine ℂ R ρ = toLine ℂ L (σ) := pullback.lift_fst _ _ _
    rw [Category.assoc, hh, polynomialChart_original, Category.assoc,
      polynomialChart_original, affineChange, ← Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    change t.map (coefficientMap ℂ L (σ)) = (t.map (coefficientMap ℂ R ρ)).map φ
    rw [Polynomial.map_map]
    rfl
  change (_ ≫ _) ≫ Q = (_ ≫ _) ≫ Q
  rw [Category.assoc, (line_square ρ φ).w, RelativeP1.polynomialChart_ground_assoc,
    Category.assoc, RelativeP1.polynomialChart_ground, affineChange,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro t
  change C (φ t) = (C t).map φ
  rw [Polynomial.map_C]

variable (a : Lˣ) (ha : (a : L) = BaseChange.scalarValue ℂ L (φ.comp ρ))

include ha in
theorem tail_change :
    (scaleIso L a).hom ≫ affineChange R L φ =
      affineChange R L φ ≫ ConicContraction.tailX ℂ R ρ := by
  change Spec.map (CommRingCat.ofHom (scale L a).toRingHom) ≫ _ = _
  rw [affineChange, tailX, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro r
    change scale L a ((C r).map φ) =
      (aeval (C (BaseChange.scalarValue ℂ R ρ) * X) (C r)).map φ
    simp [show scale L a (C (φ r)) = C (φ r) from (scale L a).commutes _]
  change scale L a (X.map φ) =
    (aeval (C (BaseChange.scalarValue ℂ R ρ) * X) X).map φ
  rw [Polynomial.map_X, Polynomial.aeval_X, scale_X, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, ha]
  rfl

theorem conic_square :
    IsPullback (α) (conicIso ℂ L (σ) a ha).hom (morphism ℂ R ρ false) (lineMap ρ φ) := by
  apply IsPullback.of_bot _ _ (line_square ρ φ)
  · rw [conicIso_hom_ground, over_base]
    exact conicChange_square _ _ _ _ _ _ _
  apply (UnitConicP1.twoChartCover ℂ L (σ) a ha).hom_ext
  intro i
  change Bool at i
  change BaseChange.polynomialChart ℂ L (σ) i ≫ _ =
    BaseChange.polynomialChart ℂ L (σ) i ≫ conicToLine ℂ L (σ) a ha ≫ _
  rw [← Category.assoc, polynomial_change, Category.assoc, polynomial_morphism,
    ← Category.assoc _ (conicToLine _ _ _ _ _), polynomialChart_conicToLine]
  cases i
  · exact (line_change ρ φ true).symm
  change _ ≫ tailX ℂ R ρ ≫ _ = ((scaleIso L a).hom ≫ _) ≫ _
  rw [Category.assoc, line_change, ← Category.assoc (scaleIso L a).hom, tail_change ρ φ a ha,
    Category.assoc]

end Generic

end WP.AlgebraicGeometry.MarkedCurves.SepTree
