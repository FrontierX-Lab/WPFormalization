import Papers.WP.Proof.AlgebraicGeometry.ActualValuedExceptionalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedOriginalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange

/-! The two projective branches of a contracted conic over its zero fibre. -/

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
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre
namespace Exceptional

variable {K : Type} [Field K] (σ : ℂ[X] →+* K) (hσ : σ X = 0)

local notation "o" => IsLocalRing.closedPoint K
local notation "F" => BaseChange.Fibre ℂ K σ
local notation "L" => RelativeP1.Line ℂ K σ
local notation "H" => RelativeP1.polynomialChart ℂ K σ
local notation "W₀" => BaseChange.polynomialChart ℂ K σ
local notation "m" => ConicContraction.morphism ℂ K σ false
local notation "e" => GeneralFibreGlobal.zeroFibreIso ℂ K σ hσ
local notation "J" => componentMorphism K


abbrev leg (b : Bool) : projectiveLine K ⟶ F := J b ≫ (e).inv

theorem leg_ground (b : Bool) :
    leg σ hσ b ≫ BaseChange.structureMorphism ℂ K σ = lineStructureMorphism K := by
  rw [leg,Category.assoc]
  exact (congrArg ((J b) ≫ ·) (GeneralFibreGlobal.zeroFibreIso_inv_ground ℂ K σ hσ)).trans
    (ZeroMarkedRigidity.component_ground K b)

theorem leg_open (b : Bool) :
    ProjectiveLineInfinity.embedding K ≫ leg σ hσ b = W₀ b := by
  rw [leg, ← Category.assoc, infinityEmbedding_component]
  change infinityChart K b ≫ _ = _
  rw [zero_infinity_comparison]
  apply pullback.hom_ext
  · exact (GeneralFieldFibre.polynomialChart_total ℂ K σ b).trans
      (BaseChange.polynomialChart_total ℂ K σ b).symm
  exact (GeneralFieldFibre.polynomialChart_ground ℂ K σ b).trans
    (BaseChange.polynomialChart_ground ℂ K σ b).symm

theorem leg_over (b : Bool) :
    (leg σ hσ b ≫ m) ≫ RelativeP1.toBase ℂ K σ = lineStructureMorphism K := by
  rw [Category.assoc, ConicContraction.over_base, leg_ground]

private theorem dense_chart {u v : projectiveLine K ⟶ L}
    (h : u ≫ RelativeP1.toBase ℂ K σ = v ≫ RelativeP1.toBase ℂ K σ)
    (hc : ProjectiveLineInfinity.embedding K ≫ u = ProjectiveLineInfinity.embedding K ≫ v) :
    u = v := by
  let := line_proper K σ
  let := ProjectiveLineGeometry.projectiveLine_reduced K
  let := ProjectiveLineGeometry.projectiveLine_irreducible K
  let : IsOpenImmersion (ProjectiveLineInfinity.embedding K) :=
    inferInstanceAs (IsOpenImmersion (linePolynomialChart K true))
  let : IsDominant (ProjectiveLineInfinity.embedding K) :=
    ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace _
      (ProjectiveLineInfinity.embedding K).isOpenEmbedding.isOpenMap⟩
  exact ext_of_isDominant_of_isSeparated _ h _ hc

/-- The contraction restricts to the original coordinate on the main component. -/
theorem main_projection : leg σ hσ false ≫ m = (absolute σ).inv := by
  apply dense_chart σ
  · rw [leg_over, ← absolute_ground, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, leg_open, ConicContraction.polynomial_morphism]
  change H true = ProjectiveLineInfinity.embedding K ≫ (absolute σ).inv
  apply (cancel_mono (absolute σ).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, absolute_chart]
  rfl

/-- The second component contracts to the origin as a morphism of schemes. -/
theorem tail_projection :
    leg σ hσ true ≫ m = lineStructureMorphism K ≫ value (0 : K) ≫ H false := by
  apply dense_chart σ
  · rw [leg_over, Category.assoc,Category.assoc, RelativeP1.polynomialChart_ground]
    change _ = _ ≫ value (0 : K) ≫ axis K
    rw [value_base,Category.comp_id]
  rw [← Category.assoc, leg_open, ConicContraction.polynomial_morphism]
  change ConicContraction.tailX ℂ K σ ≫ H false =
    linePolynomialChart K true ≫ lineStructureMorphism K ≫ value (0 : K) ≫ H false
  rw [← Category.assoc,linePolynomialChart_ground, ← Category.assoc]
  congr 1
  rw [ConicContraction.tailX,value,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  refine Polynomial.ringHom_ext (fun r => ?_) ?_
  · change aeval _ (C r) = C (eval 0 (C r))
    rw [aeval_C,eval_C]
    rfl
  change aeval (C (BaseChange.scalarValue ℂ K σ) * X) X = C (eval 0 X)
  rw [aeval_X,eval_X,show BaseChange.scalarValue ℂ K σ = 0 from hσ,map_zero,zero_mul]

end Exceptional

end WP.AlgebraicGeometry.MarkedCurves.SepTree
