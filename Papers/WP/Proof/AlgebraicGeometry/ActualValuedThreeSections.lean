import Papers.WP.Proof.AlgebraicGeometry.ActualValuedThreePatch

/-! Locate the two given marked sections in the base-changed conic chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

namespace Triples

open Generic RelativeP1 ConicContraction AxisChart

variable {R K : Type} [CommRing R] [Algebra ℂ R] [Field K]
    {S Y T V M : Scheme.{0}} {p : S ⟶ Spec (CommRingCat.of R)} [IsSeparated p]
    {z : Spec (CommRingCat.of R) ⟶ S} (F : AxisChart p z)
    (d : R) (D : Patch F.inc F.away.ι (F.projection d)) (φ : R →+* K)

local notation "ρ" => parameter d
local notation "σ" => φ.comp (ρ)
local notation "β" => Spec.map (CommRingCat.ofHom φ)
local notation "k" => Spec (CommRingCat.of K)
local notation "N" => BaseChange.polynomialChart ℂ R (ρ) true
local notation "C" => BaseChange.Fibre ℂ K (σ)
local notation "N'" => BaseChange.polynomialChart ℂ K (σ) true
local notation "α" => conicChange ℂ R (ρ) K φ (σ) rfl
local notation "G" => BaseChange.structureMorphism ℂ K (σ)
local notation "L" => RelativeP1.Line ℂ K (σ)
local notation "q" => RelativeP1.toBase ℂ K (σ)
local notation "Q" => RelativeP1.toBase ℂ R (ρ)

theorem special_change (x : R) :
    (value (φ x) ≫ (N')) ≫ (α) = (β) ≫ value x ≫ (N) := by
  rw [Category.assoc, ConicContraction.polynomial_change, ← Category.assoc, value_change,
    Category.assoc]

set_option maxHeartbeats 1000000 in
-- Compare the original section and its image in the two projections of the conic fibre.
theorem section_in_chart {s : Y ⟶ D.src} {y : Y ⟶ k}
    {j : V ⟶ Y} {t : V ⟶ pullback (F.mapped d) (contract d)}
    {a : V ⟶ C} (ht : IsPullback j t s D.inside)
    (ha : a ≫ (α) = t ≫ F.toConic d) (ha' : a ≫ (G) = j ≫ y)
    {w : Spec (CommRingCat.of R) ⟶ D.src} {x : R}
    (hw : ∃ v, v ≫ F.tail d D = w ∧ v ≫ F.tailCoord d = value x)
    (u : k ⟶ Y) (hu : u ≫ s = β ≫ w) (hu' : u ≫ y = 𝟙 _) :
    ∃ v : k ⟶ V, v ≫ j = u ∧ v ≫ a = value (φ x) ≫ (N') := by
  obtain ⟨v, hv, hv'⟩ := hw
  let g := pullback.fst (F.toConic d) (N)
  have he : u ≫ s = ((β) ≫ v ≫ g) ≫ D.inside := by
    rw [hu, ← hv, Category.assoc, Category.assoc]
  let b := ht.lift u _ he
  have hb : b ≫ j = u := ht.lift_fst _ _ _
  have hb' : b ≫ t = β ≫ v ≫ g := ht.lift_snd _ _ _
  refine ⟨b, hb, ?_⟩
  apply (conicChange_square ℂ R (ρ) K φ (σ) rfl).hom_ext
  · have h₀ : g ≫ F.toConic d = F.tailCoord d ≫ (N) := pullback.condition
    rw [Category.assoc, ha, ← Category.assoc, hb', Category.assoc, Category.assoc,
      h₀, ← Category.assoc v, hv', special_change]
  rw [Category.assoc, ha', ← Category.assoc, hb, hu', Category.assoc,
    BaseChange.polynomialChart_ground]
  exact value_base _ |>.symm

end Triples

end WP.AlgebraicGeometry.MarkedCurves.SepTree
