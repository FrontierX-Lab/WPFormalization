import Papers.WP.Proof.External.Classical.ActualIntrinsicDegreeByCuts
import Papers.WP.Proof.External.Classical.ActualInteriorCartierSamples

/-! Choose the d+1 actual intersection cycles before any target ring,
class, transfer factor, or integration functional has been specified. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter
open scoped Topology

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    [CharZero K] [IsAlgClosed K] [Uncountable K] [IsProper q] [IsIntegral W]
    (hw : topologicalKrullDim W ≤ ↑d)

include hl hm hw

theorem finite_cycle_tests {v : Fin (d + 1) → ℕ} (hv : Function.Injective v)
    (hp : ∀ j, 0 < v j) (h₁ : CofinalGeneration q L M) (h₂ : CofinalGeneration q M L) :
    ∃ (s : Fin (d + 1) → ℕ) (C : Fin (d + 1) → SurfacePointCut q),
      (∀ j, 0 < s j ∧ HasGeneratedCharts q (ray L M (v j) (s j)) ∧
        TwoLineFlag (ray L M (v j) (s j)) (ray L M (v j) (s j)) d 0 (C j).i) ∧
      ∀ {B : Type} [CommRing B] [Algebra ℝ B] (I : B →ₗ[ℝ] ℝ) (x y : B) (a : ℝ),
        a ≠ 0 → (∀ j, (actualProperCycleDegree q (C j).cycle : ℝ) =
          (s j : ℝ) ^ d * a * I (((v j : ℝ) • x + y) ^ d)) →
        InteriorCuts K I x y d := by
  choose s hs hg using fun j => all_positive_powers hl hm h₁ h₂ (hp j) Nat.one_pos
  choose C hc he using fun j => pure_degree_cut (hg j) hw
  refine ⟨s, C, fun j => ⟨hs j, hg j, hc j⟩, ?_⟩
  intro B inst alg I x y a ha ht
  apply interior_pure_cuts hl hm hw hv hp ha _ h₁ h₂
  exact fun j => ⟨s j, hs j, hg j, (he j).symm.trans (ht j)⟩


end GradedSections
end WP.NefFoundations
