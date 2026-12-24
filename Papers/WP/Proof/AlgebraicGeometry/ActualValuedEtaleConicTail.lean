import Papers.WP.Proof.AlgebraicGeometry.ActualValuedEtaleConicCentre

/-! Transport of a rational tail through a neighbourhood of its centre. -/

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

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "P" => projectiveLine K
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

open Cutting Generic AxisChart
namespace EtaleAxis

variable [Algebra ℂ R] {p : S ⟶ Spec (CommRingCat.of R)}
    {s : Spec (CommRingCat.of R) ⟶ S} (F : EtaleAxis p s) (d : R) (φ : R →+* K)
local notation "ρ" => parameter d
local notation "σ" => φ.comp (ρ)
local notation "y" => Spec.map (CommRingCat.ofHom φ)
local notation "M" => F.inc ≫ p
local notation "N" => F.projection d ≫ F.inc ≫ p
local notation "G" => fibreMap (y) (F.projection d) (p := (N)) (r := (M)) rfl
local notation "H" => RelativeP1.polynomialChart ℂ K (σ)
local notation "α" => ConicContraction.conicChange ℂ R (ρ) K φ (σ) rfl

local notation "H₀" => BaseChange.polynomialChart ℂ R (ρ) true
local notation "H₁" => BaseChange.polynomialChart ℂ K (σ) true
local notation "I" => ProjectiveLineInfinity.embedding K

/-- The exceptional component of the geometric fibre retains its affine coordinate. -/
theorem local_tail (hd : φ d = 0) :
    ∃ C : Bubble (sectionOver (y) F.lift F.lift_sec) (G),
      (I) ≫ C.tail ≫ pullback.fst (N) (y) ≫ F.toConic d =
        ConicContraction.affineChange R K φ ≫ H₀ := by
  have hσ : (σ) X = 0 := by
    change φ (parameter d X) = 0
    rw [show parameter d X = d from Polynomial.eval₂_X _ _, hd]
  obtain ⟨a,ha,hm⟩ := F.local_centre d φ
  obtain ⟨b,hb,hc⟩ := F.local_conic d φ ha
  obtain ⟨C,ht⟩ := (Exceptional.bubble (σ) hσ).pull hm hc
  refine ⟨C,?_⟩
  rw [← hb, ← Category.assoc C.tail, ht, ← Category.assoc]
  change ((I) ≫ Exceptional.leg (σ) hσ true) ≫ α = _
  rw [Exceptional.leg_open, ConicContraction.polynomial_change]

omit [Algebra ℂ R] in
theorem infinity_sec (x : K) : (value x ≫ I) ≫ π = 𝟙 _ := by
  change (value x ≫ linePolynomialChart K true) ≫ π = _
  rw [Category.assoc,linePolynomialChart_ground]
  exact value_base x

theorem centre_above {z : k ⟶ pullback (F.mapped d) (contract d)}
    {x : R} (hz : z ≫ F.toConic d = y ≫ value x ≫ H₀)
    (hd : φ d = 0) : z ≫ F.projection d = y ≫ F.lift := by
  have he : (z ≫ F.projection d) ≫ F.mapped d =
      y ≫ value (0 : R) ≫ RelativeP1.polynomialChart ℂ R (ρ) false := by
    rw [Category.assoc, projection, pullback.condition,
      ← Category.assoc, show z ≫ pullback.snd _ _ = _ from hz,
      Category.assoc, projected]
    rw [← Category.assoc, ← value_change, ← Category.assoc (y), ← value_change]
    rw [map_mul,hd,zero_mul,map_zero]
  obtain ⟨v,hv,hv'⟩ := (F.mapped_origin d).exists_lift (z ≫ F.projection d) (y) he
  rw [Category.comp_id] at hv'
  rw [← hv, hv']

theorem tail_identification (hd : φ d = 0) :
    ∃ C : Bubble (sectionOver (y) F.lift F.lift_sec) (G),
      ∀ (x : R) (w : B ⟶ pullback (F.mapped d) (contract d)),
        w ≫ F.toConic d = value x ≫ H₀ →
        (value (φ x) ≫ I) ≫ C.tail ≫ pullback.fst (N) (y) = y ≫ w := by
  obtain ⟨C,ht⟩ := F.local_tail d φ hd
  refine ⟨C,?_⟩
  intro x w hw
  let a := (value (φ x) ≫ I) ≫ C.tail ≫ pullback.fst (N) (y)
  have he : a ≫ F.toConic d = y ≫ value x ≫ H₀ := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, Category.assoc, ht, ← Category.assoc, value_change,
      Category.assoc]
  have he' : ((y) ≫ w) ≫ F.toConic d = y ≫ value x ≫ H₀ := by rw [Category.assoc,hw]
  exact pullback.hom_ext ((F.centre_above d φ he hd).trans (F.centre_above d φ he' hd).symm)
    (he.trans he'.symm)

end EtaleAxis

end WP.AlgebraicGeometry.MarkedCurves.SepTree
