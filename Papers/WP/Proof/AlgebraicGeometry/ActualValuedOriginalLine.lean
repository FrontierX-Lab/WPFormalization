import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineFieldCoordinateIso
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineAffineChanges
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalGeneric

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

open RelativeP1 NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
variable {K I : Type} [Field K] (σ : ℂ[X] →+* K)

def labelled (a : I → K) : Option I → (Spec (CommRingCat.of K) ⟶ projectiveLine K)
  | none => infinityPoint K
  | some i => affinePoint K (a i)

def absolute : Line ℂ K σ ≅ projectiveLine K :=
  (actualRelativeLine_sameGroundIso σ (evalRingHom (0 : K))).trans
    (actualRelativeLine_selfFieldIso K)

theorem absolute_chart (i : Bool) :
    polynomialChart ℂ K σ i ≫ (absolute σ).hom = linePolynomialChart K i := by
  have h : coefficientMap K K (evalRingHom (0 : K)) = RingHom.id K := by
    exact RingHom.ext fun _ => Polynomial.eval_C
  rw [absolute, Iso.trans_hom, ← Category.assoc, actualRelativeLine_sameGroundIso_chart]
  change polynomialChart K K (evalRingHom (0 : K)) i ≫ toLine K K _ = _
  rw [polynomialChart_original, h, Polynomial.mapRingHom_id]
  change Spec.map (𝟙 (CommRingCat.of (Polynomial K))) ≫ _ = _
  rw [Spec.map_id, Category.id_comp]

theorem absolute_ground :
    (absolute σ).hom ≫ lineStructureMorphism K = toBase ℂ K σ := by
  apply (twoChartCover ℂ K σ).hom_ext
  intro i
  change Bool at i
  change polynomialChart ℂ K σ i ≫ _ = polynomialChart ℂ K σ i ≫ _
  rw [← Category.assoc, absolute_chart, linePolynomialChart_ground,
    RelativeP1.polynomialChart_ground]

theorem absolute_points (a : I → K) (i : Option I) :
    points K σ a i ≫ (absolute σ).hom = labelled a i := by
  have hv (k : K) : value k =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval k : K[X] →ₐ[K] K).toRingHom) := by
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · exact Polynomial.eval_C.trans (Polynomial.aeval_C k c).symm
    exact Polynomial.eval_X.trans (Polynomial.aeval_X k).symm
  cases i <;> rw [points, Category.assoc, absolute_chart, hv] <;> rfl

theorem affine_relabel (a b : K) (ha : a ≠ 0) (x : I → K) (i : Option I) :
    labelled x i ≫ (lineAffineIso K a b ha).hom = labelled (fun j => a * x j + b) i := by
  cases i
  · exact infinityPoint_lineAffineMorphism K a b ha
  exact affinePoint_lineAffineMorphism K a b _ ha

end WP.AlgebraicGeometry.MarkedCurves.SepTree
