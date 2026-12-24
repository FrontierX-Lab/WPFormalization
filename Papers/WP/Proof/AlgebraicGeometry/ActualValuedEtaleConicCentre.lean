import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalBubbleChange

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

omit [Algebra ℂ R] in
theorem lift_sec : F.lift ≫ M = 𝟙 _ := by
  rw [← Category.assoc, F.fac, F.section_eq]

theorem mapped_ground :
    F.mapped d ≫ RelativeP1.toBase ℂ R (ρ) = M := by
  rw [mapped, Category.assoc, RelativeP1.polynomialChart_ground]
  exact F.base

theorem mapped_origin : IsPullback F.lift (𝟙 _) (F.mapped d)
    (value (0 : R) ≫ RelativeP1.polynomialChart ℂ R (ρ) false) := by
  refine IsPullback.mk' (by rw [mapped, ← Category.assoc, F.zero, Category.id_comp])
    (fun _ _ _ _ h => (cancel_mono (𝟙 _)).mp h) ?_
  intro T a b h
  exact F.cart.exists_lift a b ((cancel_mono (RelativeP1.polynomialChart ℂ R (ρ) false)).mp
    (by rw [Category.assoc, Category.assoc]; exact h))

theorem origin_change :
    IsPullback (value (0 : K) ≫ H false) (y) (lineMap (ρ) φ)
      (value (0 : R) ≫ RelativeP1.polynomialChart ℂ R (ρ) false) := by
  apply IsPullback.of_right _ _ (line_square (ρ) φ).flip
  · rw [Category.assoc, RelativeP1.polynomialChart_ground, Category.assoc,
      RelativeP1.polynomialChart_ground]
    change IsPullback (value (0 : K) ≫ axis K) (y) (y) (value (0 : R) ≫ axis R)
    rw [value_base,value_base]
    exact IsPullback.of_horiz_isIso (CommSq.mk (by simp))
  rw [Category.assoc, line_change, ← Category.assoc, ← map_zero φ, value_change,
    Category.assoc]

theorem local_centre :
    ∃ a : pullback (M) (y) ⟶ RelativeP1.Line ℂ K (σ),
      a ≫ lineMap (ρ) φ = pullback.fst (M) (y) ≫ F.mapped d ∧
      IsPullback (sectionOver (y) F.lift F.lift_sec) (𝟙 _) a (value (0 : K) ≫ H false) := by
  obtain ⟨a, ha, ha'⟩ := (line_square (ρ) φ).exists_lift
    (pullback.fst (M) (y) ≫ F.mapped d) (pullback.snd (M) (y))
    (by rw [Category.assoc,F.mapped_ground]; exact pullback.condition)
  refine ⟨a,ha,?_⟩
  apply IsPullback.of_bot _ _ (origin_change d φ)
  · rw [Category.id_comp, ha]
    simpa only [Category.comp_id] using
      (sectionOver_cart (y) F.lift F.lift_sec).paste_vert (F.mapped_origin d)
  rw [Category.id_comp]
  apply (line_square (ρ) φ).hom_ext
  · rw [Category.assoc, ha, sectionOver_fst_assoc,
      show F.lift ≫ F.mapped d = _ from (F.mapped_origin d).w,
      Category.id_comp, (origin_change d φ).w]
  rw [Category.assoc, ha', sectionOver_snd, Category.assoc,
    RelativeP1.polynomialChart_ground]
  exact (value_base _).symm

theorem local_conic {a : pullback (M) (y) ⟶ RelativeP1.Line ℂ K (σ)}
    (ha : a ≫ lineMap (ρ) φ = pullback.fst (M) (y) ≫ F.mapped d) :
    ∃ b : pullback (N) (y) ⟶ BaseChange.Fibre ℂ K (σ),
      b ≫ (α) = pullback.fst (N) (y) ≫ F.toConic d ∧
      IsPullback b (G) (ConicContraction.morphism ℂ K (σ) false) a := by
  have h : IsPullback (pullback.fst (N) (y) ≫ F.toConic d) (G) (contract d)
      (a ≫ lineMap (ρ) φ) := by
    rw [ha]
    exact (fibreMap_pullback (y) (F.projection d) rfl).flip.paste_horiz
      (IsPullback.of_hasPullback _ _).flip
  exact ⟨_, (Clean.base_change (ρ) φ).lift_fst _ _ _, h.of_right' (Clean.base_change (ρ) φ)⟩

end EtaleAxis

end WP.AlgebraicGeometry.MarkedCurves.SepTree
